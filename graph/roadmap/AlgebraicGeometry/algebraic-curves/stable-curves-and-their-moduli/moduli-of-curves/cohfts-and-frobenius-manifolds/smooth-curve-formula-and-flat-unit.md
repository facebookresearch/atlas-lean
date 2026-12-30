# The smooth-curve formula and the flat unit

Let $\Omega$ be a complex CohFT with flat unit $\mathbf 1$ and finite-dimensional semisimple Frobenius algebra $(A,\eta,\bullet,\mathbf 1)$. Use the product of $A$ for products, powers and exponentials with coefficients in $A$. Let $\theta(x)=\eta(x,\mathbf 1)$ and let $H=\sum_i e_i\bullet e^i$ be the handle element, for any pair of $\eta$-dual bases $(e_i)$ and $(e^i)$.

There is a unique series $R(z)\in\operatorname{Id}+z\operatorname{End}(A)[[z]]$ satisfying $R(z)R^*(-z)=\operatorname{Id}$ and the following formula, where $*$ is the $\eta$-adjoint. Define $a_j\in A$ by the formal identity

$$
\exp\!\left(-\sum_{j\ge 1}a_j z^j\right)=R(z)^{-1}\mathbf 1.
$$

For all $g,n\ge 0$ with $2g-2+n>0$ and $v_1,\ldots,v_n\in A$, the restriction to smooth curves is

$$
\left.\Omega_{g,n}(v_1,\ldots,v_n)\right|_{\mathcal M_{g,n}}
=\theta\!\left(H^g\,\exp\!\left(\sum_{j\ge 1}a_j\kappa_j\right)
\prod_{i=1}^n \bigl(R(\psi_i)^{-1}v_i\bigr)\right).
$$

Here $\theta$ acts on coefficients. The classes are the restrictions of the cotangent classes and of $\kappa_j=\pi_*(\psi_{n+1}^{j+1})$ for the last-mark forgetful map $\pi$. The empty product is $\mathbf 1$. The same $R$ works in every stable genus and arity.

## Depends on

- [CohFT axioms and flat unit](cohomological-field-theory-axioms.md)
- [Semisimple topological field theories and the handle element](topological-field-theory-and-semisimple-classification.md)
- [Givental's symplectic series](givental-symplectic-loop-space-and-twisted-loop-group.md)
- [Cotangent line classes](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Pointed $\kappa$-classes](../tautological-ring/kappa-classes-on-mbar-gn.md)
- [The smooth locus of the moduli of curves](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)

## Proof depends on

- [Diagonal form at framed marks](diagonal-cohft-at-framed-marks.md)
- [Looijenga's stable cohomology formula](stable-cohomology-of-pointed-curves.md)
- [Normal lines of boundary clutching maps](../stable-curves-and-deligne-mumford/excess-and-normal-bundle-of-boundary-clutching.md)
- [Pullback of $\kappa$-classes under forgetting a mark](../tautological-ring/kappa-class-pullback-formula.md)

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), [arXiv:0712.0160v3](https://arxiv.org/abs/0712.0160v3), §§0.4, 1.3(ii, iv), 2.15 and 3.5, (3.6)–(3.7), Lemma 3.8, Propositions 3.11 and 3.14, §3.16, (4.7) and (4.13), pp. 3, 5–6, 15, 17–19 and 21–23. The series denoted by $E$ there is written $R$ here.
