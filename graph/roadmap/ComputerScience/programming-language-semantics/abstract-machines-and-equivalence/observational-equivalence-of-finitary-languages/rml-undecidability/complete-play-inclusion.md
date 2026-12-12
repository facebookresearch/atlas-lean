# Observational approximation by inclusion of nonempty complete plays

Let $\Gamma\vdash M_1:\theta$ and $\Gamma\vdash M_2:\theta$ be finitary RML terms with the same type sequent. In the family-of-strategies model, write their interpretations as $(\sigma_i)_{i\in I}$ and $(\tau_i)_{i\in I}$, respectively, indexed by the components of that sequent. Write $M_1\sqsubseteq M_2$ for **observational approximation**: for every context $C[-]$ that closes both terms at type $\mathsf{unit}$, termination of $C[M_1]$ implies termination of $C[M_2]$.

For a strategy $\rho$, let $\operatorname{comp}_{+}(\rho)$ be its set of **nonempty** complete plays, with their justification pointers. Then

$$
 M_1\sqsubseteq M_2
 \quad\Longleftrightarrow\quad
 \forall i\in I,\quad \operatorname{comp}_{+}(\sigma_i)\subseteq\operatorname{comp}_{+}(\tau_i).
$$

The inclusion compares plays in the same component and in the same direction as the termination implication.

## Depends on

- [Typed terms of finitary RML](typed-terms.md)
- [Observational equivalence in finitary RML](observational-equivalence.md)
- [Complete plays of a call-by-value strategy](complete-plays.md)

## Proof depends on

Soundness of evaluation in the game model, computational adequacy at $\mathsf{unit}$, and definability of finite testing strategies.

## Expansion

Separate the two directions relating termination of a closed command to its game interpretation. State separately how a finite test distinguishing a nonempty complete play in one component is realized by a closing RML context.

## Sources

- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), pp. 315–349, Section 2, Definition 1 (observational approximation), and Section 3.4, Definition 18 and Theorem 19 (nonempty complete plays; componentwise inclusion and equality).
