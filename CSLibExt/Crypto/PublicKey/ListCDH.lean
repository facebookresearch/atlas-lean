/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# List computational Diffie–Hellman

A list adversary for the computational Diffie–Hellman (CDH) problem receives `(g ^ x, g ^ y)` and
outputs a list of group elements; it succeeds when the list contains `g ^ (x y)` (Cash, Kiltz and
Shoup, Section 8). Under CDH, no admissible list adversary whose lists have polynomially many
entries succeeds with non-negligible probability: the CDH solver that runs it and outputs a
uniformly random entry of its list loses at most the factor of the length bound.

The setting is that of `cdhGame`: `G` is a commutative group with decidable equality, `g ∈ G`,
exponents live in `ZMod q` for some `q ≠ 0` (`gpow g x = g ^ x.val`), and an adversary is a
deterministic function of uniform coins in a finite nonempty type. No other property of the group
is used: `g` need not generate `G`, and `q` need not be its order or prime, so the results hold in
particular in a prime-order group family, where `g` generates `G` of prime order `q` and
`(g ^ x, g ^ y)` is a uniform pair of elements of `G`.

* `listCdhGame q g L`: for uniform `x`, `y` and coins `s`, the list adversary `L` receives
  `(g ^ x, g ^ y)` and `s`, and wins when `g ^ (x y) ∈ L (g ^ x) (g ^ y) s`. A list may be empty
  and may repeat entries.
* `cdhOfList k L`: the CDH solver with coins `(s, r) ∈ S × Fin k!` that runs `L` with coins `s`
  and outputs the entry at position `r % m` of the list, of length `m`, or `1` when the list is
  empty. For `1 ≤ m ≤ k`, `m` divides `k!`, so for uniform `r` the position is uniform: the solver
  outputs a uniformly random entry of the list.
* `winProb_listCdhGame_le`: if every list of `L` has at most `k` entries, then
  `Pr[L wins] ≤ k · Pr[cdhOfList k L wins]`. A list that contains the answer has `m` entries with
  `1 ≤ m ≤ k`, and the answer is at one of the `m` equally likely positions.
* `listCdh_asymptoticallySecure`: for families indexed by the security parameter `n` (group
  descriptions `d` drawn from `setup n`, each giving a group `G n d`, an element `g n d` and a
  modulus `q n d ≠ 0`, and coins in `S n`) and a polynomial `ℓ` with natural coefficients: if every
  admissible family of CDH solvers with coins in `S n × Fin (ℓ(n))!` has negligible success
  probability, averaged over the description, then so has every admissible family of list
  adversaries whose lists have at most `ℓ(n)` entries, provided that the solvers
  `cdhOfList (ℓ(n))` made from such a family form an admissible family. The factor `ℓ(n)` is
  polynomially bounded, so it keeps the success probability negligible
  (`NegligibleAdv.mul_of_poly_bound`).
* `listCdh_hard_of_cdh` states the bound, in each group of such a family, and the asymptotic
  statement together.

**Efficiency.** As in `Framework.AsymptoticallySecure`, the classes of admissible adversary
families are parameters, and there is no polynomial-time model. The hypothesis that the reduction
maps admissible families to admissible families stands for the probabilistic polynomial-time
condition of the source: the solver runs the list adversary once and draws a uniform residue below
`ℓ(n)!`.

## References

* D. Cash, E. Kiltz and V. Shoup, *The Twin Diffie–Hellman Problem and Applications*,
  J. Cryptology 22(4), 2009, pp. 470–504; Section 8 of the full version of June 2008 (list
  adversaries, in the description of Shoup's DH self-corrector).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023,
  Exercise 20.19 (a CDH solver that guesses one entry of a list of candidates, which loses the
  factor of the length of the list).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open Finset Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

-- `k!` is positive, so the residues below it form a nonempty type of coins.
instance instNeZeroFactorial (k : ℕ) : NeZero k.factorial := ⟨k.factorial_ne_zero⟩

/-! ### The list experiment and the reduction to CDH -/

section Concrete

variable {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} [NeZero q] (g : G)
  {S : Type*} [Fintype S] [Nonempty S]

variable (q) in
-- The list computational Diffie–Hellman experiment: for uniform `x`, `y` and coins `s`, the list
-- adversary receives `(g ^ x, g ^ y)` and wins when its list contains `g ^ (x y)`.
noncomputable def listCdhGame (L : G → G → S → List G) : PMF Bool :=
  (uniformOfFintype (ZMod q × ZMod q × S)).map fun ω =>
    decide (gpow g (ω.1 * ω.2.1) ∈ L (gpow g ω.1) (gpow g ω.2.1) ω.2.2)

-- The CDH solver made from a list adversary `L`: with coins `(s, r)`, `r < k!`, it runs `L` with
-- coins `s` and outputs the entry at position `r % m` of the list, of length `m`, or `1` when the
-- list is empty.
def cdhOfList (k : ℕ) (L : G → G → S → List G) : G → G → S × Fin k.factorial → G :=
  fun X Y r => (L X Y r.1).getD ((r.2 : ℕ) % (L X Y r.1).length) 1

-- For `j < m` and `m ∣ M`, at least `M / m` of the residues below `M` are `j` modulo `m`.
private theorem div_le_card_filter_mod {M m j : ℕ} (hj : j < m) (hm : m ∣ M) :
    M / m ≤ (univ.filter fun r : Fin M => (r : ℕ) % m = j).card := by
  have hm0 : 0 < m := by omega
  obtain ⟨t, rfl⟩ := hm
  rw [Nat.mul_div_cancel_left t hm0]
  calc t = (univ : Finset (Fin t)).card := by simp
    _ ≤ _ := by
      refine card_le_card_of_injOn
        (fun i => ⟨j + m * i, by nlinarith [i.isLt]⟩) (fun i _ => ?_) fun i _ i' _ h => ?_
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      · simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm0 h)

-- If a list `l` with at most `k` entries contains `T`, then at least a `1 / k` share of the
-- residues `r < k!` give `T` at position `r % |l|`.
private theorem factorial_le_mul_card_getD {l : List G} {T : G} {k : ℕ} (hT : T ∈ l)
    (hl : l.length ≤ k) :
    k.factorial ≤
      k * (univ.filter fun r : Fin k.factorial => l.getD ((r : ℕ) % l.length) 1 = T).card := by
  obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
  have hm : 0 < l.length := List.length_pos_of_mem hT
  have hk : 0 < k := hm.trans_le hl
  calc k.factorial = k * (k.factorial / k) :=
        (Nat.mul_div_cancel' (Nat.dvd_factorial hk le_rfl)).symm
    _ ≤ k * (k.factorial / l.length) := Nat.mul_le_mul_left _ (Nat.div_le_div_left hl hm)
    _ ≤ k * (univ.filter fun r : Fin k.factorial => (r : ℕ) % l.length = j).card :=
        Nat.mul_le_mul_left _ (div_le_card_filter_mod hj (Nat.dvd_factorial hm hl))
    _ ≤ _ := by
        refine Nat.mul_le_mul_left _ (card_le_card fun r hr => ?_)
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        rw [hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjT]

-- **The list-to-CDH reduction.** If every list of `L` has at most `k` entries, then `L` wins the
-- list experiment at most `k` times as often as `cdhOfList k L` wins the CDH experiment.
theorem winProb_listCdhGame_le (k : ℕ) (L : G → G → S → List G)
    (hL : ∀ X Y s, (L X Y s).length ≤ k) :
    winProb (listCdhGame q g L) ≤ k * winProb (cdhGame q g (cdhOfList k L)) := by
  -- The test of the CDH solver on `((x, y, s), r)`.
  let win : (ZMod q × ZMod q × S) × Fin k.factorial → Bool := fun p =>
    decide (cdhOfList k L (gpow g p.1.1) (gpow g p.1.2.1) (p.1.2.2, p.2) =
      gpow g (p.1.1 * p.1.2.1))
  let e : (ZMod q × ZMod q × S) × Fin k.factorial ≃ ZMod q × ZMod q × (S × Fin k.factorial) :=
    { toFun := fun p => (p.1.1, p.1.2.1, (p.1.2.2, p.2))
      invFun := fun ω => ((ω.1, ω.2.1, ω.2.2.1), ω.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hB : (univ.filter fun ω : ZMod q × ZMod q × (S × Fin k.factorial) =>
      decide (cdhOfList k L (gpow g ω.1) (gpow g ω.2.1) ω.2.2 = gpow g (ω.1 * ω.2.1)) =
        true).card =
      ∑ ω : ZMod q × ZMod q × S, (univ.filter fun r => win (ω, r) = true).card := by
    rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun ω _ => (card_filter _ _).symm
  have hcount : (univ.filter fun ω : ZMod q × ZMod q × S =>
      decide (gpow g (ω.1 * ω.2.1) ∈ L (gpow g ω.1) (gpow g ω.2.1) ω.2.2) = true).card *
        k.factorial ≤
      k * ∑ ω : ZMod q × ZMod q × S, (univ.filter fun r => win (ω, r) = true).card := by
    rw [card_filter, sum_mul, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with h
    · rw [one_mul]
      simp only [decide_eq_true_eq] at h
      have hfilter : (univ.filter fun r => win (ω, r) = true) =
          univ.filter fun r : Fin k.factorial =>
            (L (gpow g ω.1) (gpow g ω.2.1) ω.2.2).getD
              ((r : ℕ) % (L (gpow g ω.1) (gpow g ω.2.1) ω.2.2).length) 1 =
              gpow g (ω.1 * ω.2.1) := by
        ext r
        simp [win, cdhOfList]
      rw [hfilter]
      exact factorial_le_mul_card_getD h (hL _ _ _)
    · simp
  rw [listCdhGame, cdhGame, winProb_map_uniform, winProb_map_uniform, hB]
  have key : ∀ a b c f k : ℝ, 0 < c → 0 < f → a * f ≤ k * b → a / c ≤ k * (b / (c * f)) := by
    intro a b c f k hc hf h
    rw [div_le_iff₀ hc, show k * (b / (c * f)) * c = k * b / f by field_simp, le_div_iff₀ hf]
    exact h
  have hΩ : (0 : ℝ) < Fintype.card (ZMod q × ZMod q × S) := by exact_mod_cast Fintype.card_pos
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hcard : (Fintype.card (ZMod q × ZMod q × (S × Fin k.factorial)) : ℝ) =
      Fintype.card (ZMod q × ZMod q × S) * k.factorial := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  rw [hcard]
  exact key _ _ _ _ _ hΩ hf (by exact_mod_cast hcount)

end Concrete

/-! ### Asymptotic statement -/

-- A success probability bounded by `c` times another survives averaging over `μ`.
private theorem winProb_bind_le_mul {α : Type*} (μ : PMF α) (F F' : α → PMF Bool) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, winProb (F a) ≤ c * winProb (F' a)) :
    winProb (μ.bind F) ≤ c * winProb (μ.bind F') := by
  have hle : (μ.bind F) true ≤ ENNReal.ofReal c * (μ.bind F') true := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [mul_left_comm]
    gcongr
    rw [← ENNReal.ofReal_toReal ((F a).apply_ne_top true),
      ← ENNReal.ofReal_toReal ((F' a).apply_ne_top true), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h a)
  have := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((μ.bind F').apply_ne_top _)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

-- A polynomial with natural coefficients is eventually below a power of its argument.
private theorem exists_eval_le_pow (p : Polynomial ℕ) :
    ∃ N d : ℕ, ∀ n, N ≤ n → p.eval n ≤ n ^ d := by
  refine ⟨max 1 (p.eval 1), p.natDegree + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hsum : p.eval 1 = ∑ i ∈ range (p.natDegree + 1), p.coeff i := by
    simp [Polynomial.eval_eq_sum_range]
  calc p.eval n = ∑ i ∈ range (p.natDegree + 1), p.coeff i * n ^ i :=
        Polynomial.eval_eq_sum_range n
    _ ≤ ∑ i ∈ range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
        refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 ?_)
        exact Nat.lt_succ_iff.mp (mem_range.mp hi)
    _ = p.eval 1 * n ^ p.natDegree := by rw [hsum, sum_mul]
    _ ≤ n * n ^ p.natDegree := Nat.mul_le_mul_right _ (le_of_max_le_right hn)
    _ = n ^ (p.natDegree + 1) := by rw [pow_succ, mul_comm]

section Asymptotic

variable {D S : ℕ → Type*} {G : (n : ℕ) → D n → Type*} [∀ n d, CommGroup (G n d)]
  [∀ n d, DecidableEq (G n d)] {q : (n : ℕ) → D n → ℕ} [∀ n d, NeZero (q n d)]
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (setup : (n : ℕ) → PMF (D n))
  (g : (n : ℕ) → (d : D n) → G n d)

-- Under CDH for the solvers made from list adversaries, every admissible family of list
-- adversaries whose lists have at most `ℓ(n)` entries has negligible success probability.
theorem listCdh_asymptoticallySecure (ℓ : Polynomial ℕ)
    (AdmL : ((n : ℕ) → (d : D n) → G n d → G n d → S n → List (G n d)) → Prop)
    (AdmB : ((n : ℕ) → (d : D n) → G n d → G n d → S n × Fin (ℓ.eval n).factorial → G n d) →
      Prop)
    (hred : ∀ L, AdmL L → (∀ n d X Y s, (L n d X Y s).length ≤ ℓ.eval n) →
      AdmB fun n d => cdhOfList (ℓ.eval n) (L n d))
    (hCDH : AsymptoticallySecure
      (fun n (B : (d : D n) → G n d → G n d → S n × Fin (ℓ.eval n).factorial → G n d) =>
        winProb ((setup n).bind fun d => cdhGame (q n d) (g n d) (B d))) AdmB) :
    AsymptoticallySecure
      (fun n (L : (d : D n) → G n d → G n d → S n → List (G n d)) =>
        winProb ((setup n).bind fun d => listCdhGame (q n d) (g n d) (L d)))
      fun L => AdmL L ∧ ∀ n d X Y s, (L n d X Y s).length ≤ ℓ.eval n := by
  rintro L ⟨hL, hlen⟩
  obtain ⟨N, e, hN⟩ := exists_eval_le_pow ℓ
  refine ((hCDH _ (hred L hL hlen)).mul_of_poly_bound (g := fun n => ((ℓ.eval n : ℕ) : ℝ)) (d := e)
    ⟨N, fun n hn => ⟨by positivity, by exact_mod_cast hN n hn⟩⟩).mono fun n => ?_
  exact winProb_bind_le_mul (setup n) _ _ (by positivity) fun d =>
    winProb_listCdhGame_le (g n d) (ℓ.eval n) (L n d) (hlen n d)

variable (S q) in
/-- **List CDH is hard under CDH.** For each $n \in \mathbb{N}$ let $\mathrm{setup}_n$ be a
distribution on a type $D_n$ of group descriptions; let each description $d$ give a commutative
group $G_{n,d}$, an element $g = g_{n,d}$ and a modulus $q_{n,d} \ge 1$, and for $h \in G_{n,d}$ and
$a \in \mathbb{Z}/q_{n,d}$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the representative of $a$
in $\{0, \dots, q_{n,d} - 1\}$. Let $S_n$ be a finite nonempty set of coins. A list adversary $L$
maps $X, Y \in G_{n,d}$ and $s \in S_n$ to a list $L(X, Y, s)$ of elements of $G_{n,d}$, possibly
empty or with repeated entries; in the list experiment $x, y \in \mathbb{Z}/q_{n,d}$ and $s$ are
uniform and independent, and $L$ succeeds when $L(g^x, g^y, s)$ contains $g^{xy}$. A CDH solver $B$
with coins in a finite nonempty set $R$ maps $X$, $Y$ and $r \in R$ to an element of $G_{n,d}$; in
the CDH experiment $x$, $y$ and $r$ are uniform and independent, and $B$ succeeds when
$B(g^x, g^y, r) = g^{xy}$. For $k \in \mathbb{N}$ the solver $B_k(L)$ made from $L$ has coins
$(s, r) \in S_n \times \{0, \dots, k! - 1\}$: it computes the list $L(X, Y, s)$, of length $m$, and
outputs its entry at position $r \bmod m$, counting from $0$, or the identity $1$ if the list is
empty; for $1 \le m \le k$, $m$ divides $k!$, so for uniform $r$ this is a uniformly random entry of
the list. Then:

1. for all $n$, $d$ and $k$, and every list adversary $L$ whose lists have at most $k$ entries,
   the success probability of $L$ is at most $k$ times that of $B_k(L)$;
2. let $\ell$ be a polynomial with natural coefficients. Take any class of admissible families
   $(L_n)_n$ of list adversaries, where $L_n$ may depend on the description $d$, and any class of
   admissible families of CDH solvers with coins in $S_n \times \{0, \dots, \ell(n)! - 1\}$, which
   may depend on $d$ too, such that the solvers $B_{\ell(n)}(L_n)$ made from an admissible family
   whose lists have at most $\ell(n)$ entries form an admissible family. If every admissible family
   of CDH solvers has negligible success probability, averaged over $d$ drawn from
   $\mathrm{setup}_n$ (the CDH assumption), then so has every admissible family of list adversaries
   whose lists have at most $\ell(n)$ entries. A function of $n$ is negligible when for every $c$
   it is at most $1/n^c$ for all large $n$.

In particular this holds in a prime-order group family, where $g_{n,d}$ generates $G_{n,d}$ and
$q_{n,d}$ is its prime order.

Source: D. Cash, E. Kiltz and V. Shoup, *The Twin Diffie–Hellman Problem and Applications*,
J. Cryptology 22(4), 2009, pp. 470–504, Section 8 of the full version (list adversaries), and
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 20.19 (guessing one entry of a list of candidates). -/
theorem listCdh_hard_of_cdh :
    (∀ n (d : D n) (k : ℕ) (L : G n d → G n d → S n → List (G n d)),
      (∀ X Y s, (L X Y s).length ≤ k) →
        winProb (listCdhGame (q n d) (g n d) L) ≤
          k * winProb (cdhGame (q n d) (g n d) (cdhOfList k L))) ∧
    ∀ (ℓ : Polynomial ℕ)
      (AdmL : ((n : ℕ) → (d : D n) → G n d → G n d → S n → List (G n d)) → Prop)
      (AdmB : ((n : ℕ) → (d : D n) → G n d → G n d → S n × Fin (ℓ.eval n).factorial →
        G n d) → Prop),
      (∀ L, AdmL L → (∀ n d X Y s, (L n d X Y s).length ≤ ℓ.eval n) →
        AdmB fun n d => cdhOfList (ℓ.eval n) (L n d)) →
      AsymptoticallySecure
        (fun n (B : (d : D n) → G n d → G n d → S n × Fin (ℓ.eval n).factorial → G n d) =>
          winProb ((setup n).bind fun d => cdhGame (q n d) (g n d) (B d))) AdmB →
      AsymptoticallySecure
        (fun n (L : (d : D n) → G n d → G n d → S n → List (G n d)) =>
          winProb ((setup n).bind fun d => listCdhGame (q n d) (g n d) (L d)))
        fun L => AdmL L ∧ ∀ n d X Y s, (L n d X Y s).length ≤ ℓ.eval n :=
  ⟨fun n d k L hL => winProb_listCdhGame_le (g n d) k L hL,
    fun ℓ AdmL AdmB hred hCDH => listCdh_asymptoticallySecure setup g ℓ AdmL AdmB hred hCDH⟩

end Asymptotic

end Cslib.Crypto.PublicKey.Assumptions
