# Iso-recursive types: safety without normalization

Consider the call-by-value lambda calculus with the unit type, function types $a \to b$, binary products $a \times b$, binary sums $a + b$, type variables $t$ and recursive types $\mu t.\, a$ binding $t$ in $a$ ([types](../iso-recursive-types/ty.md)). Its [terms](../iso-recursive-types/tm.md) are unannotated: $\mathrm{unit}$, variables, abstractions $\lambda x.\, e$, applications $e_1\, e_2$, $\mathrm{fold}(e)$, $\mathrm{unfold}(e)$, pairs $\langle e_1, e_2 \rangle$, $\mathrm{fst}(e)$, $\mathrm{snd}(e)$, injections $\mathrm{inl}(e)$, $\mathrm{inr}(e)$, and case analysis $\mathrm{case}(e, f, g)$ whose branches $f$ and $g$ are functions.

- **[Typing](../iso-recursive-types/has-type.md)** $\Gamma \vdash e : a$ has the usual rules for $\mathrm{unit}$, variables, abstraction, application, pairs, projections and injections. The recursive rules are: $\mathrm{fold}(e) : \mu t.\, a$ when $e : [\mu t.\, a / t]\, a$, and $\mathrm{unfold}(e) : [\mu t.\, a / t]\, a$ when $e : \mu t.\, a$. Finally, $\mathrm{case}(e, f, g) : c$ when $e : a + b$, $f : a \to c$ and $g : b \to c$.
- **[Values](../iso-recursive-types/value.md)** are $\mathrm{unit}$, every abstraction, and $\mathrm{fold}(v)$, $\langle v, w \rangle$, $\mathrm{inl}(v)$ and $\mathrm{inr}(v)$ for values $v$ and $w$, so $\mathrm{fold}$ is eager.
- **[Reduction](../iso-recursive-types/step.md)** $e \mapsto e'$ is call by value, left to right, with $v$ and $w$ values.
  - Contractions: $(\lambda x.\, e)\, v \mapsto [v/x]\, e$, $\mathrm{unfold}(\mathrm{fold}(v)) \mapsto v$, $\mathrm{fst}\langle v, w \rangle \mapsto v$, $\mathrm{snd}\langle v, w \rangle \mapsto w$, $\mathrm{case}(\mathrm{inl}(v), f, g) \mapsto f\, v$ and $\mathrm{case}(\mathrm{inr}(v), f, g) \mapsto g\, v$.
  - Congruences: an application reduces its function, then its argument once the function is a value. A pair reduces its left component, then its right one once the left is a value. $\mathrm{fold}$, $\mathrm{unfold}$, $\mathrm{fst}$, $\mathrm{snd}$, $\mathrm{inl}$ and $\mathrm{inr}$ reduce their argument, and $\mathrm{case}$ reduces only its scrutinee.

For a type $\tau$, the [self-referential type](../iso-recursive-types/iso-recursive-types-a-closed-term-of-every-type/self-ty.md) is $\mathrm{self}(\tau) = \mu t.\, t \to \tau$, with $t$ not free in $\tau$. Let $\omega = \lambda y.\, \mathrm{unfold}(y)\, y$, and let [$\mathrm{fix}$](../iso-recursive-types/iso-recursive-types-a-closed-term-of-every-type/fix-self.md) be the closed term $\mathrm{unfold}(\mathrm{fold}(\omega))\, \mathrm{fold}(\omega)$, which is Harper's $\mathrm{fix}\{\tau\}(x.x) = \mathrm{unroll}(\mathrm{self}\{\tau\}(y.\, \mathrm{unroll}(y)))$. Then:

1. **Preservation.** If $\Gamma \vdash e : a$ and $e \mapsto e'$, then $\Gamma \vdash e' : a$, in every context $\Gamma$.
2. **Progress.** If $\vdash e : a$ with $e$ closed, then $e$ is a value or $e \mapsto e'$ for some $e'$.
3. **No normalization.** For every type $\tau$, $\vdash \mathrm{fix} : \tau$. Yet $\mathrm{fix}$ is not normalizing: no term that $\mathrm{fix}$ reduces to in zero or more steps is in normal form.

## Remarks

The source's claims beyond the statement above. After the dynamics of folding and unfolding, rules (20.3a)–(20.3d), Harper writes: "The bracketed premise and rule are included for an eager interpretation of the introduction form, and omitted for a lazy interpretation." (Section 20.1). He also writes that "The self-referential type self(τ) can be used to define general recursion for any type." and that "It follows that recursive types can be used to define a non-terminating expression of every type, fix{τ}(x.x)." (Section 20.3).

## Sources

- R. Harper, *Practical Foundations for Programming Languages*, 2nd ed., Cambridge University Press, 2016, author's copy <https://www.cs.cmu.edu/~rwh/pfpl/2nded.pdf>: Section 20.1 (rules 20.1–20.3 and Theorem 20.1, "1. If e : τ and e ↦ e′, then e′ : τ. 2. If e : τ, then either e val, or there exists e′ such that e ↦ e′.") and Section 20.3 (the self-referential type $\mathrm{self}(\tau) = \mathrm{rec}(t.\, t \rightharpoonup \tau)$, $\mathrm{self}\{\tau\}(x.e) = \mathrm{fold}(\lambda(x : \mathrm{self}(\tau))\, e)$, $\mathrm{unroll}(e) = \mathrm{unfold}(e)(e)$ and $\mathrm{fix}\{\tau\}(x.e) = \mathrm{unroll}(\mathrm{self}\{\tau\}(y.\, [\mathrm{unroll}(y)/x]e))$).
- R. Harper, *Practical Foundations for Programming Languages*, Cambridge University Press, 2012 (draft edition of 2012): Section 16.1 (rules 16.1–16.3, eager and lazy readings of $\mathrm{fold}$, Theorem 16.1) and Section 16.3 (self-referential types $\mathrm{self}(\tau) = \mathrm{rec}(t.\, t \to \tau)$ and the derivation of general recursion).
