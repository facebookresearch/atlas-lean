# Encoding closed SK terms as types

The encoding $E$ maps a closed SK term to a type expression in the fixed context $\Gamma_{\rm SK}$ of $F^\omega_{\cdot\cdot}$. It is defined by recursion on the term:

$$
E(\mathsf S)=S,\qquad E(\mathsf K)=K,\qquad E(s\,t)=E(s)\odot E(t).
$$

Here $S,K$ and $\odot$ on the right are the three type variables at the start of $\Gamma_{\rm SK}$. In particular, $E(s)\odot E(t)$ applies the binary operator $\odot$ to the two encoded terms; it does not apply $E(s)$ to $E(t)$.

## Depends on

- [Closed SK terms](closed-sk-terms.md)
- [The interval context for the SK equations](interval-context.md)

## Proof depends on

None.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §6, p. 69:24, the three encoding clauses before Theorem 6.1.
