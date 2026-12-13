/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# A finite reduction to additive approximate circuit average

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.2, Computational Problem 2.29, Theorem 2.30 and Corollary 2.31, pp. 27–28. Vadhan gives a
proof sketch for the completeness of an asymptotic promise problem. This contribution proves the
finite circuit transformation and its acceptance guarantees; it does not compile Turing machines
or assert the complete complexity-class result.
-/

public section

namespace MathlibExt.Complexity.CircuitAveragePromise

open Finset Real

/-- **Boolean circuits with shared wires.** Inputs are named by a finite index type in the
applications. A bus binding evaluates each child once and makes its value available alongside
the original inputs to the remaining circuit. This syntax uses bounded-fan-in Boolean gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Theorem 2.30, p. 27, uses circuits simulating machines; this finite gate representation and
its costs are the model used here. -/
inductive Circuit : Type → Type 1 where
  | var {I} (i : I) : Circuit I
  | lit {I} (b : Bool) : Circuit I
  | neg {I} (p : Circuit I) : Circuit I
  | conj {I} (p q : Circuit I) : Circuit I
  | disj {I} (p q : Circuit I) : Circuit I
  | bus {I} (k : ℕ) (src : Fin k → Circuit I) (body : Circuit (Fin k ⊕ I)) : Circuit I

namespace Circuit
variable {I J : Type}

/-- **Evaluate a Boolean circuit.** On a fixed assignment, each bus reference reads its named
child output; no fresh randomness is drawn at a gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Computational Problem 2.29, p. 27, uses the uniform circuit mean; here this is the deterministic
evaluation underlying that mean. -/
def eval : {I : Type} → Circuit I → (I → Bool) → Bool
  | _, .var i, x => x i
  | _, .lit b, _ => b
  | _, .neg p, x => !(eval p x)
  | _, .conj p q, x => eval p x && eval q x
  | _, .disj p q, x => eval p x || eval q x
  | _, .bus _ f c, x => eval c (Sum.elim (fun j ↦ eval (f j) x) x)

/-- **Boolean operation count.** Count AND, OR and NOT nodes, counting each saved bus entry
once. Selecting, duplicating and fixing wires have zero gate cost in this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, states polynomial-time completeness; here only finite gate counts are
modeled. -/
def gates : {I : Type} → Circuit I → ℕ
  | _, .var _ | _, .lit _ => 0
  | _, .neg p => gates p + 1
  | _, .conj p q | _, .disj p q => gates p + gates q + 1
  | _, .bus _ f c => (∑ j, gates (f j)) + gates c

private def liftPins {k : ℕ} (f : I → Bool ⊕ J) : Fin k ⊕ I → Bool ⊕ (Fin k ⊕ J) :=
  Sum.elim (fun j ↦ .inr (.inl j)) (fun i ↦ (f i).map id Sum.inr)
private def pins : {I J : Type} → (I → Bool ⊕ J) → Circuit I → Circuit J
  | _, _, f, .var i => (f i).elim lit var
  | _, _, _, .lit b => .lit b
  | _, _, f, .neg p => .neg (pins f p)
  | _, _, f, .conj p q => .conj (pins f p) (pins f q)
  | _, _, f, .disj p q => .disj (pins f p) (pins f q)
  | _, _, f, .bus k v c => .bus k (fun j ↦ pins f (v j)) (pins (liftPins f) c)

private theorem pins_spec (C : Circuit I) (f : I → Bool ⊕ J) : (pins f C).gates = C.gates ∧
    ∀ y, (pins f C).eval y = C.eval (fun i ↦ (f i).elim id y) := by
  induction C generalizing J with
  | var i => cases he : f i <;> simp [pins,he,eval,gates]
  | lit => exact ⟨rfl,fun _ ↦ rfl⟩
  | neg p ih => simp [pins,gates,eval,(ih f).1,(ih f).2]
  | conj p q hp hq | disj p q hp hq => simp [pins,gates,eval,(hp f).1,(hp f).2,(hq f).1,(hq f).2]
  | bus k v c hv hc =>
    constructor
    · simp [pins,gates,(hc (liftPins f)).1,(hv _ f).1]
    · intro y; simp only [pins,eval,(hc (liftPins f)).2,(hv _ f).2]
      congr 1; funext j; cases j with
      | inl => rfl
      | inr i => cases he : f i <;> simp [liftPins,he]

/-- **Hardwire the data input, keeping the coin wires.** For a circuit with disjoint data and
coin inputs, replace data references by their Boolean constants, keeping all gate connections.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, fixes the ordinary input in a simulation circuit; here this transformation
is defined directly on syntax. -/
def fixInput (C : Circuit (I ⊕ J)) (x : I → Bool) : Circuit J :=
  pins (Sum.elim (.inl ∘ x) Sum.inr) C

/-- **Gate and evaluation identities for fixing input.** The residual circuit has the original
gate count and, for each assignment of its remaining wires, agrees with the original circuit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, uses input hardwiring; the exact count is ours. -/
theorem fix_spec (C : Circuit (I ⊕ J)) (x : I → Bool) :
    (C.fixInput x).gates = C.gates ∧ ∀ r, (C.fixInput x).eval r = C.eval (Sum.elim x r) := by
  obtain ⟨hg,he⟩ := pins_spec C (Sum.elim (.inl ∘ x) Sum.inr); refine ⟨hg,fun r ↦ ?_⟩
  rw [fixInput,he]; congr 1; funext j; cases j <;> rfl

end Circuit

variable {I J : Type}

private noncomputable def mean {A : Type} [Fintype A] (f : A → ℝ) := (∑ a, f a) / Fintype.card A
private def bit (b : Bool) : ℝ := if b then 1 else 0

/-- **Uniform circuit average.** For a circuit on finitely many bit wires, average its 0/1
output over all assignments, with every bit string weighted equally.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Computational Problem 2.29, p. 27; here the mean is a finite sum. -/
noncomputable def mu [Fintype I] [DecidableEq I] (C : Circuit I) := mean (fun x ↦ bit (C.eval x))

/-- **Acceptance over the coin inputs.** Fix a data input and average the evaluated circuit over
all assignments to the coin wires, each independently uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, separates data and coins; here both are finite. -/
noncomputable def acceptance [Fintype J] [DecidableEq J] (C : Circuit (I ⊕ J)) (x : I → Bool) :=
  mean (fun r ↦ bit (C.eval (Sum.elim x r)))

/-- **Finite hardwiring reduction and deterministic pullback.**
Suppose the source circuit's uniform-coin acceptance is at least $h$ on yes inputs and at most
$l$ on no inputs. For $0\le l\le p$, $p+\varepsilon<h\le1$ and $\varepsilon>0$, fixing $x$ gives
a CA instance with mean strictly above $p+\varepsilon$ or at most $p$, respectively. A
deterministic CA solver correct on these two sets therefore decides the source promise by one
call. The assumptions $0\le l$, $\varepsilon>0$ and $h\le1$ are not used by the proof; they keep
the promise in its natural range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.29 and Theorem 2.30, p. 27; Corollary 2.31, p. 28; here the reduction starts with a
supplied circuit, not a uniform machine simulation. -/
theorem reduce [Fintype J] [DecidableEq J] (C : Circuit (I ⊕ J)) (Y N : Set (I → Bool))
    {l h p ε : ℝ}
    (_hl : 0 ≤ l) (hlp : l ≤ p) (_he : 0 < ε) (hph : p + ε < h) (_hh : h ≤ 1)
    (hy : ∀ x ∈ Y, h ≤ acceptance C x) (hn : ∀ x ∈ N, acceptance C x ≤ l) :
    (∀ x ∈ Y, p + ε < mu (C.fixInput x)) ∧ (∀ x ∈ N, mu (C.fixInput x) ≤ p) ∧
    ∀ D : Circuit J → Bool, (∀ c, p + ε < mu c → D c = true) → (∀ c, mu c ≤ p → D c = false) →
      (∀ x ∈ Y, D (C.fixInput x) = true) ∧ (∀ x ∈ N, D (C.fixInput x) = false) := by
  have eq (x) : mu (C.fixInput x) = acceptance C x := by simp only [mu, acceptance,(C.fix_spec x).2]
  have y x hx := hph.trans_le (hy x hx); have n x hx := (hn x hx).trans hlp
  simp_rw [← eq] at y n
  exact ⟨y,n,fun _ dy dn ↦ ⟨fun x hx ↦ dy _ (y x hx),fun x hx ↦ dn _ (n x hx)⟩⟩

private def votes {A : Type} (v : A → Bool) {k : ℕ} (z : Fin k → A) : ℕ := ∑ j, (v (z j)).toNat

private theorem mean_coord {A : Type} [Fintype A] [Nonempty A] {k : ℕ} (v : A → ℝ) (j : Fin k) :
    mean (fun z : Fin k → A ↦ v (z j)) = mean v := by
  classical
  let e := (Equiv.piSplitAt j (fun _ ↦ A)).symm
  rw [mean, ← e.sum_comp (fun z ↦ v (z j)), ← Fintype.card_congr e, Fintype.sum_prod_type]
  simp [e, Equiv.piSplitAt_symm_apply, mean, Fintype.card_prod, ← sum_mul, mul_comm]
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

private theorem tail {A : Type} [Fintype A] [Nonempty A] (v : A → Bool) {k : ℕ} (hk : 0 < k)
    (s : ℝ) (hs : |s| ≤ 1) {a : ℝ} (ha : 0 < a) :
    mean (fun z : Fin k → A ↦ bit (decide (k*a ≤ s * (votes v z - k * mean (bit ∘ v))))) ≤
      exp (-2 * k * a^2) := by
  classical
  let f (z : Fin k → A) : ℝ := ∑ j, s * bit (v (z j))
  have hf (z) : f z = s * votes v z := by
    simp only [f,votes,Nat.cast_sum,mul_sum]; apply sum_congr rfl; intro j _
    cases v (z j) <;> simp [bit]
  let M : ℝ := Fintype.card A
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hE : ∑ z, (∏ _j : Fin k, M⁻¹) * f z = s * (k * mean (bit ∘ v)) := by
    simp only [prod_const, card_univ, Fintype.card_fin, f, mul_sum]; rw [sum_comm]
    have coord (j : Fin k) : ∑ z : Fin k → A, M⁻¹^k * (s * bit (v (z j))) = s * mean (bit ∘ v) := by
      rw [← mean_coord (bit ∘ v) j]; simp [mean, M, ← mul_sum, div_eq_mul_inv]; ring
    simp only [coord,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have H := mcdiarmid_product_general (fun (_ : Fin k) (_ : A) ↦ M⁻¹) (fun _ _ ↦ by positivity)
    (fun _ ↦ by simp [M,Fintype.card_ne_zero]) f (fun _ ↦ 1) (fun _ ↦ zero_le_one) (k*a)
    (mul_pos (Nat.cast_pos.mpr hk) ha) (fun j x y eq ↦ by
      dsimp [f]; rw [← sum_sub_distrib, sum_eq_single j]
      · rw [← mul_sub, abs_mul]; cases v (x j) <;> cases v (y j) <;> simp [bit, hs]
      · intro l _ hl; rw [eq l hl, sub_self]
      · simp)
  rw [hE] at H
  simp only [hf, ← mul_sub, prod_const, card_univ, Fintype.card_fin, sum_const, one_pow,
    nsmul_eq_mul, mul_one] at H
  change (∑ z : Fin k → A, if decide _ then (1 : ℝ) else 0) / _ ≤ _
  simp only [decide_eq_true_eq, sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  convert H using 1
  · simp [M, div_eq_mul_inv]
  · congr 1; have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk; field_simp

/-- **Midpoint sampler for the two CA promise cases.**
On $k>0$ independent uniform input assignments evaluate the circuit once each. Accept when the
fraction of true outputs exceeds $p+\varepsilon/2$. On either promised side the error fraction is
at most $\exp(-k\varepsilon^2/2)$, hence at most $1/3$ for $k\varepsilon^2\ge2\ln3$. The promise
is strict above $p+\varepsilon$ and inclusive below $p$; no answer is required in the gap. The
assumptions $p\ge0$ and $p+\varepsilon<1$ are not used by the proof.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.29 and Theorem 2.30, p. 27, use sampling for membership; here the finite error bound is
explicit and does not assert a machine simulation time. -/
theorem sampler [Fintype I] [DecidableEq I] (C : Circuit I) {p ε : ℝ} (he : 0 < ε)
    (_hp : 0 ≤ p) (_hgap : p + ε < 1) {k : ℕ} (hk : 0 < k) :
    let answer (z : Fin k → I → Bool) := decide (k * (p + ε / 2) <
      ((univ.filter fun j ↦ C.eval (z j)).card : ℝ))
    let err (b : Bool) := ((univ.filter fun z ↦ answer z ≠ b).card : ℝ) /
      (2 : ℝ)^(Fintype.card I * k)
    (p + ε < mu C → err true ≤ exp (-k * ε^2 / 2)) ∧
    (mu C ≤ p → err false ≤ exp (-k * ε^2 / 2)) ∧
    (2 * log 3 ≤ k * ε^2 → exp (-k * ε^2 / 2) ≤ 1/3) := by
  intro answer err
  have h k' (hk' : |k'| ≤ 1) := tail C.eval hk k' hk' (half_pos he)
  have hcount (z : Fin k → I → Bool) :
      votes C.eval z = (univ.filter fun j ↦ C.eval (z j)).card := by
    rw [votes,card_filter]; apply sum_congr rfl; intro j _; cases C.eval (z j) <;> rfl
  have hn : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have aux (b : Bool) (s : ℝ) (hs : |s| ≤ 1) (H : ∀ z, answer z ≠ b →
      k * (ε/2) ≤ s * (votes C.eval z - k * mu C)) : err b ≤ exp (-k * ε^2 / 2) := by
    let event (z : Fin k → I → Bool) := k * (ε/2) ≤ s * (votes C.eval z - k * mu C)
    have sub : (univ.filter fun z ↦ answer z ≠ b) ⊆ univ.filter event := fun z hz ↦
      mem_filter.mpr ⟨mem_univ _, H z (mem_filter.mp hz).2⟩
    have hx := h s hs
    change (∑ z, if decide (event z) then (1 : ℝ) else 0) / _ ≤ _ at hx
    simp only [decide_eq_true_eq,sum_boole,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat, ← pow_mul] at hx
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (by positivity : 0 ≤ (2 : ℝ)^(Fintype.card I * k))).trans
    exact hx.trans_eq (by congr 1; ring)
  refine ⟨fun hy ↦ aux true (-1) (by norm_num) (fun z hz ↦ ?_),
    fun hn' ↦ aux false 1 (by norm_num) (fun z hz ↦ ?_), fun hs ↦ ?_⟩
  · have h' : (votes C.eval z : ℝ) ≤ k * (p + ε/2) := by simpa [answer,hcount] using hz
    linarith only [h',mul_lt_mul_of_pos_left hy hn]
  · have h' : k * (p + ε/2) < (votes C.eval z : ℝ) := by simpa [answer,hcount] using hz
    linarith only [h',mul_le_mul_of_nonneg_left hn' hn.le]
  · rw [one_div, ← exp_log (by norm_num : (0 : ℝ) < 3), ← exp_neg]; apply exp_le_exp.mpr; linarith

namespace Circuit
-- State wire j records that at least j votes have already been seen. Save the whole next
-- state once, so using it in two gates does not copy a counting subcircuit.
private def tick {c : ℕ} (w : I) (a : Fin (c + 1) → Circuit I) (j : Fin (c + 1)) : Circuit I :=
  if j.val = 0 then .lit true else .disj (a j) (.conj (.var w) (a ⟨j.val-1,by omega⟩))
private def count (c : ℕ) : {I : Type} → (t : ℕ) → (Fin t → I) →
    (Fin (c + 1) → Circuit I) → Circuit I
  | _, 0, _, a => a (Fin.last c)
  | _, t+1, w, a => .bus (c + 1) (tick (w 0) a) (count c t (fun j ↦ .inr (w j.succ))
      (fun j ↦ .var (.inl j)))
private theorem count_eval {c t b : ℕ} (w : Fin t → I) (a : Fin (c + 1) → Circuit I) (x : I → Bool)
    (ha : ∀ j, (a j).eval x = decide (j.val ≤ b)) :
    (count c t w a).eval x = decide (c ≤ b + ∑ j, (x (w j)).toNat) := by
  induction t generalizing I b with
  | zero => simpa [count] using ha (Fin.last c)
  | succ t ih =>
    rw [count,eval, Fin.sum_univ_succ, ← Nat.add_assoc]; apply ih (b := b + (x (w 0)).toNat)
    intro j; simp only [eval,Sum.elim_inl,tick]; split_ifs with h
    · simp [eval,h]
    · simp only [eval,ha]; cases h' : x (w 0) <;> simp; omega
private theorem count_size {c t : ℕ} (w : Fin t → I) (a : Fin (c + 1) → Circuit I)
    (ha : ∀ j, (a j).gates = 0) : (count c t w a).gates ≤ t * (2*(c + 1)) := by
  induction t generalizing I with
  | zero => simp [count,ha]
  | succ t ih =>
    rw [count,gates,Nat.succ_mul,add_comm (t * _)]
    apply Nat.add_le_add _ (ih _ _ (fun _ ↦ rfl))
    calc _ ≤ ∑ _j : Fin (c + 1), 2 := sum_le_sum fun j _ ↦ by unfold tick; split <;> simp [gates,ha]
         _ = _ := by simp [Nat.mul_comm]

/-- **Independent majority circuit.** Build $k$ copies on disjoint coin blocks, save the votes,
and compute strict majority by a shared threshold counter. A tie gives false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, uses amplification; the counter is built here. -/
def amplify (C : Circuit I) (k : ℕ) : Circuit (Fin k × I) := .bus k
  (fun j ↦ pins (fun i ↦ Sum.inr (j,i)) C)
  (count (k/2+1) k Sum.inl (fun j ↦ .lit (decide (j.val = 0))))

/-- **Semantics and size of compiled repetitions.** On every input the saved votes are the
individual circuit evaluations. The implementation uses at most $k|C|+2k(\lfloor k/2\rfloor+2)$
ordinary gates, including its majority stage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27; the finite implementation and count are ours. -/
theorem amplify_spec (C : Circuit I) (k : ℕ) :
    (∀ r, (C.amplify k).eval r = decide (k/2 < ∑ j, (C.eval (fun i ↦ r (j,i))).toNat)) ∧
    (C.amplify k).gates ≤ k * C.gates + k * (2 * (k/2+2)) := by
  constructor
  · intro r; simp only [amplify,eval]; rw [count_eval (b := 0) (ha := by simp [eval])]
    simp only [Nat.zero_add,Sum.elim_inl,(pins_spec C _).2,Sum.elim_inr]; rfl
  · simp only [amplify,gates,(pins_spec C _).1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact Nat.add_le_add_left (count_size _ _ (fun _ ↦ rfl)) _
end Circuit

/-- **Any fixed target gap below one after amplification.**
At a data input $x$, suppose the source circuit accepts with probability at least $2/3$ or at
most $1/3$, respectively. For $k>0$ choose a threshold $p\ge\exp(-k/18)$, which may be rational.
If $2p+\varepsilon<1$, the amplified hardwired circuit maps these cases to strict CA-yes and
inclusive CA-no. The bound uses no assumption that the promise is exhaustive. The assumption
$\varepsilon>0$ is not used by the proof.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 2.30, p. 27, amplifies before fixing input; here an explicit finite repetition bound is
given, not a uniform complexity-class completeness result. -/
theorem amplified_reduction [Fintype J] [DecidableEq J] (C : Circuit (I ⊕ J)) (x : I → Bool)
    {ε p : ℝ} (_he : 0 < ε) (k : ℕ) (hk : 0 < k) (hp : exp (-(k : ℝ) / 18) ≤ p) :
    let A := (C.fixInput x).amplify k
    2 * p + ε < 1 → (2 / 3 ≤ acceptance C x → p + ε < mu A) ∧
      (acceptance C x ≤ 1 / 3 → mu A ≤ p) := by
  intro A hg
  let B := C.fixInput x
  let n := Fintype.card (Fin k → J → Bool)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let yes := univ.filter fun z : Fin k → J → Bool ↦ k/2 < votes B.eval z
  have H : mu A = (yes.card : ℝ) / n := by
    unfold mu mean; rw [← (Equiv.curry (Fin k) J Bool).symm.sum_comp,
      ← Fintype.card_congr (Equiv.curry (Fin k) J Bool).symm]
    change (∑ z, bit ((B.amplify k).eval (Function.uncurry z))) / _ = _
    simp only [(B.amplify_spec k).1,bit,decide_eq_true_eq,sum_boole]; rfl
  have hμ : mean (bit ∘ B.eval) = acceptance C x := by simp [B,mean,acceptance,(C.fix_spec x).2]
  have bound (s : ℝ) (hs : |s| ≤ 1) (E : Finset (Fin k → J → Bool)) (hE : ∀ z ∈ E,
      k * (1/6 : ℝ) ≤ s * (votes B.eval z - k * acceptance C x)) : (E.card : ℝ) / n ≤ p := by
    let T := univ.filter fun z : Fin k → J → Bool ↦
      k * (1/6 : ℝ) ≤ s * (votes B.eval z - k * mean (bit ∘ B.eval))
    have hsub : E ⊆ T := fun z hz ↦ mem_filter.mpr ⟨mem_univ _, hμ ▸ hE z hz⟩
    have ht := tail B.eval hk s hs (by norm_num : 0 < (1/6 : ℝ))
    change (∑ z, if decide _ then (1 : ℝ) else 0) / (n : ℝ) ≤ _ at ht
    simp only [decide_eq_true_eq,sum_boole] at ht
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hn.le).trans
    apply ht.trans; convert hp using 2; ring
  rw [H]; constructor
  · intro hy
    have hb := bound (-1) (by norm_num) yesᶜ (fun z hz ↦ by
      have hm : votes B.eval z ≤ k/2 := by simpa [yes] using hz
      have hn' : 2 * votes B.eval z ≤ k := by omega
      have hR : (2 : ℝ) * votes B.eval z ≤ k := by exact_mod_cast hn'
      linarith only [hR,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k)])
    rw [card_compl, Nat.cast_sub (card_le_univ _),sub_div] at hb
    change (n : ℝ)/n - _ ≤ p at hb; rw [div_self hn.ne'] at hb; linarith
  · intro hl; apply bound 1 (by norm_num); intro z hz
    have hm : k/2 < votes B.eval z := (mem_filter.mp hz).2
    have hh : k < 2 * votes B.eval z := by omega
    have hR : (k : ℝ) < 2 * votes B.eval z := by exact_mod_cast hh
    linarith only [hR,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)]

end MathlibExt.Complexity.CircuitAveragePromise
