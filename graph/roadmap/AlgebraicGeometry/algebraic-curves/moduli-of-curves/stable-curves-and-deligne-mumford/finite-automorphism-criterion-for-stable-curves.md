# Finite automorphism and ampleness criterion for stable curves

For a prestable $n$-marked nodal curve $(C; p_1, \dots, p_n)$ of arithmetic genus $g$ over an algebraically closed field $k$, componentwise stability $2g_v - 2 + n_v > 0$, finiteness of $\operatorname{Aut}(C; p_1, \dots, p_n)$, and ampleness of $\omega_C(\sum_{i=1}^n p_i)$ are all equivalent.

Let $\omega_C$ denote the dualizing sheaf of the nodal curve $C$, and let $\nu \colon \widetilde{C} = \bigsqcup_{v \in V} C_v \to C$ be its normalization. For each irreducible component $C_v$, the pullback $\nu^*(\omega_C(\sum_{i=1}^n p_i))|_{C_v}$ is isomorphic to the logarithmic canonical line bundle $\omega_{C_v}(D_v)$, where $D_v$ is the reduced divisor of the $n_v$ special points on $C_v$, so its degree is

$$\deg\!\left(\nu^*\!\left(\omega_C\!\left(\sum_{i=1}^n p_i\right)\right)\Big|_{C_v}\right) = 2g_v - 2 + n_v.$$

Then the following four conditions are equivalent:

1. $(C; p_1, \dots, p_n)$ is stable, i.e., $2g_v - 2 + n_v > 0$ for every $v \in V$;
2. the group scheme $\underline{\operatorname{Aut}}_k(C; p_1, \dots, p_n)$ of automorphisms fixing $p_1, \dots, p_n$ pointwise is finite and unramified (equivalently, its Lie algebra $\operatorname{Hom}_{\mathcal{O}_C}(\Omega^1_C(\sum_{i=1}^n p_i), \mathcal{O}_C) = 0$ and the abstract group $\operatorname{Aut}(C; p_1, \dots, p_n)$ is finite);
3. the invertible sheaf $\omega_C(\sum_{i=1}^n p_i)$ is ample on $C$;
4. the tensor power $\omega_C(\sum_{i=1}^n p_i)^{\otimes m}$ is very ample with vanishing $H^1$ for every integer $m \ge 3$.

When $2g - 2 + n > 0$ and $\operatorname{char}(k) = 0$, the order of $\operatorname{Aut}(C; p_1, \dots, p_n)$ is uniformly bounded in terms of $(g, n)$ alone.

## Depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Marked Aut](../../../not-yet-classified/marked-curve-stabilization/marked-aut.md)
- [Is Stable](../../../not-yet-classified/marked-curve-stabilization/is-stable.md)

## Proof depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Marked Aut](../../../not-yet-classified/marked-curve-stabilization/marked-aut.md)
- [Is Stable](../../../not-yet-classified/marked-curve-stabilization/is-stable.md)
- [Riemann's equality in large degree, from Riemann–Roch](../../divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §1, Theorem 1.2 and Corollary 1.3, pp. 77–80, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §1, Corollary 1.9, pp. 166–170, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter X, §3–§4, pp. 103–112, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
