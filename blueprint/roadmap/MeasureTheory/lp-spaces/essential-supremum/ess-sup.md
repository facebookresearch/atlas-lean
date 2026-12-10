# Essential supremum of a function

Let $\alpha$ be a set with a σ-algebra and a measure $\mu$, and let $\beta$ be a conditionally complete lattice. The
essential supremum of a function $f \colon \alpha \to \beta$ with respect to $\mu$ is the limit superior of $f$ along
the filter of sets whose complement is $\mu$-null,

$$\operatorname*{ess\,sup}_\mu f = \inf\,\{c \in \beta : f(x) \le c \text{ for } \mu\text{-almost every } x \in \alpha\},$$

the infimum being that of $\beta$. In a complete lattice, such as $[0, \infty]$, this infimum always exists. In a
conditionally complete lattice, the infimum operation also assigns a value to a set that is empty or has no lower
bound, and the order does not determine that value.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the definition: [`MeasureTheory.essSup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/EssSup.lean#L46 "MeasureTheory.essSup"), the limit superior of $f$ along the almost-everywhere filter of $\mu$, with [`Filter.limsup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/LiminfLimsup.lean#L74 "Filter.limsup") and [`Filter.limsSup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/LiminfLimsup.lean#L61 "Filter.limsSup"), the infimum of the $a$ with $f(x) \le a$ eventually along the filter.
