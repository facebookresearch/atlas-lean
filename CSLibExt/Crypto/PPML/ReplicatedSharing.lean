/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Replicated three-party secret sharing with zero-sharing multiplication

Three parties, indexed by `Fin 3` with addition modulo $3$, share a secret $x$ of an abelian group
$R$ as $x = x_0 + x_1 + x_2$, party $i$ holding the pair $(x_i, x_{i+1})$ (`pair`). A sharing of
$x$ draws the triple uniformly among those that sum to $x$ (`shareDist`). Any two parties together
hold all three shares, and the pair of a single party is uniform on $R \times R$, whatever $x$ is
(`shareDist_spec`).

Over a commutative ring $R$, a linear combination $ax + by + c$ with public $a$, $b$, $c$ is
computed locally, with $c$ added to share $0$ (`linComb`, `linComb_spec`). To multiply, party $i$
computes $z_i = x_iy_i + x_{i+1}y_i + x_iy_{i+1}$ from its pairs (`localProducts`); each of the
nine products $x_jy_{j'}$ occurs exactly once among $z_0$, $z_1$, $z_2$, so these sum to $xy$.
Party $i$ then sends $z_i + \alpha_i$ to party $i - 1$, where $\alpha$ is a sharing of zero, so
that party $i$ holds the pair $(z_i + \alpha_i, z_{i+1} + \alpha_{i+1})$ (`reshare`). These
shares sum to $xy$, and when $\alpha$ is drawn uniformly among the triples that sum to $0$, the
reshared triple is distributed as a fresh sharing of $xy$ (`reshare_spec`). In the realization of
the zero sharings by a keyed function $F$, a one-time setup independently samples one key per party
(`prfZeroSharingSetup`), after which party $i$ holds $k_i$ and $k_{i-1}$
(`PRFZeroSharingState.keyView`). At every invocation, party $i$ computes
$\alpha_i = F(k_i, j) - F(k_{i-1}, j)$ at the current counter value $j$ (`prfZeroSharing`), and the
counter advances (`prfZeroSharingStep`). The three values sum to zero (`prfZeroSharing_spec`).

## Main definitions

* `pair`: the pair of shares that a party holds.
* `shareDist`: the sharing of a secret, uniform among the triples of shares that sum to it.
* `linComb`: the local linear combination of two sharings with public coefficients.
* `localProducts`: the local products $z_i$ of the multiplication.
* `reshare`: the shares $z_i + \alpha_i$ after resharing with a zero sharing $\alpha$.
* `PRFZeroSharingState`: the three setup keys and current counter value.
* `prfZeroSharingSetup`: independent uniform keys with a fixed initial counter.
* `prfZeroSharing`: the zero sharing computed from a keyed function, three keys and a counter value.
* `prfZeroSharingStep`: one keyed zero-sharing invocation followed by a counter update.

## Main statements

* `shareDist_spec`: two distinct parties together determine all three shares, and the pair of one
  party is uniform under the sharing of every secret.
* `linComb_spec`: the linear combination shares $ax + by + c$, and each party computes its pair of
  it from its own pairs.
* `reshare_spec`: the local products sum to $xy$ and are computed locally, resharing with any
  triple that sums to $0$ keeps the sum $xy$, and resharing with a uniform zero sharing gives the
  sharing of $xy$.
* `prfZeroSharing_spec`: the zero sharing from a keyed function sums to $0$, and each party computes
  its value from its two keys.

## Implementation notes

Parties and shares are indexed by `Fin 3 = {0, 1, 2}`: party or share $i \in \{1, 2, 3\}$ of the
sources is index $i - 1$ here, so the first share, to which a linear combination adds its constant,
is share $0$. The sources work modulo an integer: Wagh et al. define the replicated sharing modulo
any $m$ and use $m = 2^\ell$, $m = 2$ and a small prime, and Evans, Kolesnikov and Rosulek take the
shares in a ring and the keyed function with values in a field. Here the group or ring $R$ is
arbitrary, finite where a distribution is drawn on it; the tests instantiate $R = \mathbb Z/2^k$.

The keys of the zero sharing follow Wagh et al., party $i$ holding $k_i$ and $k_{i-1}$ and computing
$F(k_i, j) - F(k_{i-1}, j)$; Evans, Kolesnikov and Rosulek index them the other way, party $i$
holding $k_i$ and $k_{i+1}$ and computing $F(k_i, j) - F(k_{i+1}, j)$. Only the sum of the three
values is stated about this realization: no security statement is made, and in particular nothing
about the pseudorandomness of the values when $F$ is a pseudorandom function.

## References

* Sameer Wagh, Shruti Tople, Fabrice Benhamouda, Eyal Kushilevitz, Prateek Mittal and Tal Rabin,
  *Falcon: Honest-Majority Maliciously Secure Framework for Private Deep Learning*, Proceedings on
  Privacy Enhancing Technologies 2021(1), 188–208: §3.1 and §3.2, p. 193, and Figure 6, p. 207.
* David Evans, Vladimir Kolesnikov and Mike Rosulek, *A Pragmatic Introduction to Secure
  Multi-Party Computation*, NOW Publishers (2018), §7.1.2, pp. 128–130 in the authors' copy
  (version of June 11, 2022).
-/

@[expose] public section

open Finset

namespace Cslib.Crypto.PPML.ReplicatedSharing

open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply uniformOfFintype)

variable {R K C : Type*}

/-- **State of the keyed zero-sharing generator.** The state consists of one key `keys i` chosen
by each of the three parties and a counter. After party `i` sends `keys i` to party `i + 1`, party
`i` holds `keys i` and `keys (i - 1)`, as recorded by `PRFZeroSharingState.keyView`.

Source: introduced here for the one-time setup of Wagh et al. (*Falcon*, Proceedings on Privacy
Enhancing Technologies 2021(1), Figure 6, p. 207). -/
structure PRFZeroSharingState (K C : Type*) where
  /-- The independently sampled key of each party. -/
  keys : Fin 3 → K
  /-- The current counter value. -/
  counter : C

/-- **The keys held by one party.** After the setup transmission, party `i` holds its own key
`keys i` and the key `keys (i - 1)` received from party `i - 1`.

Source: introduced here for the setup of Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing
Technologies 2021(1), Figure 6, p. 207). -/
def PRFZeroSharingState.keyView (state : PRFZeroSharingState K C) (i : Fin 3) : K × K :=
  (state.keys i, state.keys (i - 1))

/-- **One-time setup for keyed zero sharing.** For a finite nonempty key type, sample the three
parties' keys independently and uniformly and pair them with the fixed initial counter. The
resulting holdings are given by `PRFZeroSharingState.keyView`.

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), Figure 6,
p. 207. -/
noncomputable def prfZeroSharingSetup [Fintype K] [Nonempty K] (initial : C) :
    PMF (PRFZeroSharingState K C) :=
  (uniformOfFintype (Fin 3 → K)).map fun keys => ⟨keys, initial⟩

/-- **Replicated three-party sharing: the pair a party holds.** For a triple of shares
$x = (x_0, x_1, x_2)$, indexed by `Fin 3` with addition modulo $3$, and a party $i$, the pair
$(x_i, x_{i+1})$ that party $i$ holds.

Source: introduced here, for the pairs that the parties hold in the replicated secret sharing of
Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.1, p. 193), which
is stated there for shares modulo an integer $m$. -/
def pair (x : Fin 3 → R) (i : Fin 3) : R × R :=
  (x i, x (i + 1))

/-- **Replicated three-party sharing of a secret.** Let $R$ be a finite abelian group and let
$x \in R$. The sharing of $x$ is the uniform distribution on the triples
$(x_0, x_1, x_2) \in R^3$ with $x_0 + x_1 + x_2 = x$.

Source: introduced here, for the replicated secret sharing of Wagh et al. (*Falcon*, Proceedings on
Privacy Enhancing Technologies 2021(1), §3.1, p. 193), which is stated there for shares modulo an
integer $m$ that sum to the secret and are "otherwise random". -/
noncomputable def shareDist [AddCommGroup R] [Fintype R] [DecidableEq R] (x : R) :
    PMF (Fin 3 → R) :=
  uniformOfFinset {s | ∑ i, s i = x} (show Finset.Nonempty _ from ⟨Pi.single 0 x, by simp⟩)

/-- **Local linear combination of replicated sharings.** Let $R$ be a commutative ring, let
$a, b, c \in R$ and let $x$ and $y$ be triples of shares. The triple whose entry $j$ is
$a x_j + b y_j$, plus $c$ for $j = 0$.

Source: introduced here, for the linear operations of Wagh et al. (*Falcon*, Proceedings on Privacy
Enhancing Technologies 2021(1), §3.2, p. 193), which are stated there for shares modulo an integer
$m$ and public constants $a$, $b$, $c$. -/
def linComb [CommRing R] (a b c : R) (x y : Fin 3 → R) : Fin 3 → R :=
  fun j => a * x j + b * y j + if j = 0 then c else 0

/-- **Multiplication of replicated sharings: the local products.** Let $R$ be a commutative ring and
let $x$ and $y$ be triples of shares. The triple $z$ with $z_i = x_iy_i + x_{i+1}y_i + x_iy_{i+1}$,
indices modulo $3$.

Source: introduced here, for the local products of the multiplication $\Pi_{\mathrm{Mult}}$ of
Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2, p. 193), which
is stated there for shares modulo an integer $m$. -/
def localProducts [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  fun i => x i * y i + x (i + 1) * y i + x i * y (i + 1)

/-- **Multiplication of replicated sharings: resharing.** Let $R$ be a commutative ring and let
$x$, $y$ and $\alpha$ be triples of shares. The triple whose entry $i$ is $z_i + \alpha_i$, where
$z$ is the triple of local products of $x$ and $y$: the value that party $i$ sends to party $i - 1$,
so that party $i$ holds the pair $(z_i + \alpha_i, z_{i+1} + \alpha_{i+1})$.

Source: introduced here, for the resharing in the multiplication $\Pi_{\mathrm{Mult}}$ of
Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2, p. 193), which
is stated there for shares modulo an integer $m$ and a 3-out-of-3 secret sharing $\alpha$ of $0$.
-/
def reshare [CommRing R] (x y α : Fin 3 → R) : Fin 3 → R :=
  localProducts x y + α

/-- **Zero sharing from a keyed function.** Let $R$ be an abelian group, let $F : K \to C \to R$ be
a keyed function, let $k = (k_0, k_1, k_2)$ be keys and let $j \in C$ be a counter value. The triple
whose entry $i$ is $F(k_i, j) - F(k_{i-1}, j)$, indices modulo $3$, computed by party $i$, which
holds the keys $k_i$ and $k_{i-1}$.

Source: introduced here, for the 3-out-of-3 randomness of Wagh et al. (*Falcon*, Proceedings on
Privacy Enhancing Technologies 2021(1), §3.2, p. 193, and Figure 6, p. 207), which is stated there
modulo $L = 2^\ell$, for $F$ a PRF (§3.2) or "any seeded PNRG" (Figure 6), with the key $k_i$
shared between the parties $P_i$ and $P_{i+1}$ (§3.2) and a counter incremented after each use. -/
def prfZeroSharing [AddCommGroup R] {K C : Type*} (F : K → C → R) (k : Fin 3 → K) (j : C) :
    Fin 3 → R :=
  fun i => F (k i) j - F (k (i - 1)) j

/-- **One keyed zero-sharing invocation and counter update.** Apply `prfZeroSharing` to the three
setup keys at the current counter, return its three values, preserve the keys, and replace the
counter by `next counter`. Taking `C = ℕ` and `next = Nat.succ` is the source's `cnt++` operation.

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2,
p. 193, and Figure 6, p. 207. -/
def prfZeroSharingStep [AddCommGroup R] (F : K → C → R) (next : C → C)
    (state : PRFZeroSharingState K C) : (Fin 3 → R) × PRFZeroSharingState K C :=
  (prfZeroSharing F state.keys state.counter, {state with counter := next state.counter})

-- The image of a uniform distribution on a finite set under a map that is injective on it.
private theorem map_uniformOfFinset {α β : Type*} [DecidableEq β] {s : Finset α}
    (hs : s.Nonempty) {t : Finset β} (ht : t.Nonempty) (f : α → β) (hf : Set.InjOn f s)
    (hst : s.image f = t) : (uniformOfFinset s hs).map f = uniformOfFinset t ht := by
  classical
  ext b
  rw [PMF.map_apply]
  simp only [uniformOfFinset_apply]
  by_cases hb : b ∈ t
  · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 (hst ▸ hb : b ∈ s.image f)
    rw [tsum_eq_single a₀]
    · simp only [ha₀, ↓reduceIte, ← hst, Finset.card_image_of_injOn hf,
        Finset.mem_image_of_mem f ha₀]
    · intro a ha
      by_cases has : a ∈ s
      · have hne : f a₀ ≠ f a := fun h => ha (hf has ha₀ h.symm)
        simp [hne]
      · simp [has]
  · simp only [hb, ↓reduceIte]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    by_cases has : a ∈ s
    · have hne : b ≠ f a := fun h => hb (hst ▸ h ▸ Finset.mem_image_of_mem f has)
      simp [hne]
    · simp [has]

-- Every index is one of `i`, `i + 1` and `i + 2`.
private theorem eq_or_eq_add_one_or_eq_add_two (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

-- The sum of a triple, starting from any index.
private theorem sum_eq_add_add [AddCommMonoid R] (s : Fin 3 → R) (i : Fin 3) :
    ∑ j, s j = s i + s (i + 1) + s (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change s 0 + s 1 + s 2 = s 1 + s 2 + s 0
    abel
  · change s 0 + s 1 + s 2 = s 2 + s 0 + s 1
    abel

/-- **Replicated sharing: two parties hold every share, and one party's pair is uniform.** Let $R$
be a finite abelian group and let $x \in R$. Parties and shares are indexed modulo $3$.
* For every two distinct parties $i \ne i'$ there is a map that recovers every triple of shares
  $s$ from the pairs $(s_i, s_{i+1})$ and $(s_{i'}, s_{i'+1})$.
* For every party $i$, when the triple $s$ is drawn uniformly among those with
  $s_0 + s_1 + s_2 = x$, the pair $(s_i, s_{i+1})$ is uniform on $R \times R$, so its
  distribution is the same for every $x$.

Source's version: Wagh et al. define the sharing modulo an integer $m$, the shares being "otherwise
random"; Evans, Kolesnikov and Rosulek state the hiding for 3-out-of-3 additive sharing "in an
appropriate ring, such as Z2 for Boolean circuits".

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.1,
p. 193, for the sharing; both properties are derived here. Evans, Kolesnikov and Rosulek,
*A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018), §7.1.2,
p. 129 in the authors' copy (version of June 11, 2022), state that two of the three shares of an
additive sharing perfectly hide the secret from the party that holds them. -/
theorem shareDist_spec [AddCommGroup R] [Fintype R] [DecidableEq R] (x : R) :
    (∀ i i' : Fin 3, i ≠ i' →
      ∃ f : R × R → R × R → Fin 3 → R, ∀ s : Fin 3 → R, f (pair s i) (pair s i') = s) ∧
    ∀ i : Fin 3, (shareDist x).map (fun s => pair s i) = uniformOfFintype (R × R) := by
  refine ⟨fun i i' hii' => ?_, fun i => ?_⟩
  · refine ⟨fun p q j => if j = i then p.1 else if j = i + 1 then p.2 else if j = i' then q.1
      else q.2, fun s => funext fun j => ?_⟩
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp_all [pair]
  · refine map_uniformOfFinset _ _ _ (fun s hs s' hs' h => ?_) ?_
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hs hs'
      simp only [pair, Prod.mk.injEq] at h
      have h2 : s (i + 2) = s' (i + 2) := by
        have e := sum_eq_add_add s i
        have e' := sum_eq_add_add s' i
        rw [hs, h.1, h.2] at e
        rw [hs', e] at e'
        exact add_left_cancel e'
      funext j
      rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
      exacts [h.1, h.2, h2]
    · refine Finset.eq_univ_of_forall fun p => Finset.mem_image.2 ⟨fun j =>
        if j = i then p.1 else if j = i + 1 then p.2 else x - p.1 - p.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [sum_eq_add_add _ i]
        fin_cases i <;> simp
      · fin_cases i <;> simp [pair]

/-- **Linear combinations of replicated sharings are computed locally.** Let $R$ be a commutative
ring and let $a, b, c \in R$. For triples of shares $x$ and $y$, let $w$ be the triple with
$w_j = a x_j + b y_j$, plus $c$ for $j = 0$. Then
$w_0 + w_1 + w_2 = a(x_0 + x_1 + x_2) + b(y_0 + y_1 + y_2) + c$, and there is a map $g$ such
that $(w_i, w_{i+1}) = g(i, (x_i, x_{i+1}), (y_i, y_{i+1}))$ for all $x$, $y$ and every party $i$,
indices modulo $3$.

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2
(linear operations), p. 193, which states it for shares modulo $m$. -/
theorem linComb_spec [CommRing R] (a b c : R) :
    (∀ x y : Fin 3 → R, ∑ j, linComb a b c x y j = a * ∑ j, x j + b * ∑ j, y j + c) ∧
    ∃ g : Fin 3 → R × R → R × R → R × R, ∀ (x y : Fin 3 → R) (i : Fin 3),
      pair (linComb a b c x y) i = g i (pair x i) (pair y i) := by
  refine ⟨fun x y => ?_, ⟨fun i p q => (a * p.1 + b * q.1 + if i = 0 then c else 0,
    a * p.2 + b * q.2 + if i + 1 = 0 then c else 0), fun x y i => rfl⟩⟩
  simp only [linComb, Fin.sum_univ_three]
  simp
  ring

/-- **Multiplication of replicated sharings: the product and its fresh sharing.** Let $R$ be a
commutative ring, let $x$ and $y$ be triples of shares and let
$z_i = x_iy_i + x_{i+1}y_i + x_iy_{i+1}$, indices modulo $3$.
* $z_0 + z_1 + z_2 = \sum_{j, j'} x_j y_{j'}$, a sum in which each of the nine products occurs
  once, and $z_0 + z_1 + z_2 = (x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$.
* There is a map $g$ such that $z_i = g((x_i, x_{i+1}), (y_i, y_{i+1}))$ for all $x$, $y$ and
  every party $i$.
* For every triple $\alpha$ with $\alpha_0 + \alpha_1 + \alpha_2 = 0$, the reshared values
  $z_i + \alpha_i$ sum to $(x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$.
* If $R$ is finite and $\alpha$ is drawn uniformly among the triples that sum to $0$, the triple
  $(z_i + \alpha_i)_i$ is uniform among the triples that sum to
  $(x_0 + x_1 + x_2)(y_0 + y_1 + y_2)$: it is distributed as a sharing of the product.

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2
($\Pi_{\mathrm{Mult}}$), p. 193, which states for shares modulo $m$ that the parties compute the
local products locally, that these form a 3-out-of-3 sharing of the product and that resharing
with a 3-out-of-3 sharing of zero gives a 2-out-of-3 sharing of it. Evans, Kolesnikov and Rosulek,
*A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018), §7.1.2,
p. 129 in the authors' copy (version of June 11, 2022), state the sum of the nine products and the
last point informally: "it suffices to compute all terms" $x_a \cdot y_b$, and the parties add "a
random additive sharing of zero" to obtain "an independent sharing of xy". -/
theorem reshare_spec [CommRing R] (x y : Fin 3 → R) :
    ∑ i, localProducts x y i = ∑ j, ∑ j', x j * y j' ∧
    ∑ i, localProducts x y i = (∑ j, x j) * ∑ j, y j ∧
    (∃ g : R × R → R × R → R, ∀ (x y : Fin 3 → R) (i : Fin 3),
      localProducts x y i = g (pair x i) (pair y i)) ∧
    (∀ α : Fin 3 → R, ∑ i, α i = 0 → ∑ i, reshare x y α i = (∑ j, x j) * ∑ j, y j) ∧
    ∀ [Fintype R] [DecidableEq R],
      (shareDist (0 : R)).map (reshare x y) = shareDist ((∑ j, x j) * ∑ j, y j) := by
  have hz : ∑ i, localProducts x y i = ∑ j, ∑ j', x j * y j' := by
    simp only [localProducts, Fin.sum_univ_three]
    simp
    ring
  have hprod : ∑ i, localProducts x y i = (∑ j, x j) * ∑ j, y j := by
    rw [hz, Finset.sum_mul_sum]
  have hres : ∀ α : Fin 3 → R, ∑ i, α i = 0 → ∑ i, reshare x y α i = (∑ j, x j) * ∑ j, y j := by
    intro α hα
    simp only [reshare, Pi.add_apply, Finset.sum_add_distrib, hα, add_zero, hprod]
  refine ⟨hz, hprod, ⟨fun p q => p.1 * q.1 + p.2 * q.1 + p.1 * q.2, fun x y i => rfl⟩, hres,
    fun {_ _} => ?_⟩
  refine map_uniformOfFinset _ _ _ (fun α _ α' _ h => add_left_cancel h) ?_
  ext v
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact hres α hα
  · intro hv
    refine ⟨v - localProducts x y, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, hv, hprod]
    · simp [reshare]

/-- **Zero sharing from a keyed function: the values sum to zero.** Let $R$ be an abelian group and
let $F : K \to C \to R$ be a keyed function. For all keys $k = (k_0, k_1, k_2)$ and every counter
value $j \in C$, the values $\alpha_i = F(k_i, j) - F(k_{i-1}, j)$ satisfy
$\alpha_0 + \alpha_1 + \alpha_2 = 0$. There is a map $g$ such that $\alpha_i = g((k_i, k_{i-1}), j)$
for all $k$, $j$ and every party $i$.

Source's version: Wagh et al. compute $\alpha_i = F_{k_i}(\mathrm{cnt}) - F_{k_{i-1}}(\mathrm{cnt})$
modulo $L$, for $F$ a PRF in §3.2 and "any seeded PNRG" in Figure 6; Evans, Kolesnikov and Rosulek
index the keys the other way, for a pseudorandom function with values in a field.

Source: Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2
(correlated randomness), p. 193, and Figure 6 ($\Pi_{\mathrm{Prep}}$), p. 207; Evans, Kolesnikov
and Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018),
§7.1.2, p. 130 in the authors' copy (version of June 11, 2022). -/
theorem prfZeroSharing_spec [AddCommGroup R] {K C : Type*} (F : K → C → R) :
    (∀ (k : Fin 3 → K) (j : C), ∑ i, prfZeroSharing F k j i = 0) ∧
    ∃ g : K × K → C → R, ∀ (k : Fin 3 → K) (j : C) (i : Fin 3),
      prfZeroSharing F k j i = g (k i, k (i - 1)) j := by
  refine ⟨fun k j => ?_, ⟨fun p j => F p.1 j - F p.2 j, fun k j i => rfl⟩⟩
  rw [Fin.sum_univ_three]
  change F (k 0) j - F (k 2) j + (F (k 1) j - F (k 0) j) + (F (k 2) j - F (k 1) j) = 0
  abel

end Cslib.Crypto.PPML.ReplicatedSharing
