# Semisimple reconstruction of the $v_1$ shift

Let $r\ge 3$ be an integer and extend Witten's $r$-spin theory $W^r$ to $\mathbb C$. For $\epsilon\in\mathbb C$, set $\gamma=r\epsilon v_1$. For every stable pair $(g,n)$ of nonnegative integers and every $n$-tuple $\mathbf v$ of states, define

$$
\widetilde W^{r,\epsilon}_{g,n}(\mathbf v)=
\sum_{m\ge 0}\frac{1}{m!}(p_m)_*W^r_{g,n+m}(\mathbf v,\gamma^{\otimes m}),
$$

where $p_m$ forgets the final $m$ markings and stabilizes the curve. The sum is finite, and $\widetilde W^{r,0}=W^r$.

**Theorem.** For $\epsilon\ne 0$ this shifted theory is a semisimple cohomological field theory with flat unit $v_0$. Its degree-zero part $w$ on basis vectors with $A=\sum_i a_i$ is

$$
w_{g,n}(v_{a_1},\ldots,v_{a_n})=
\begin{cases}
(r-1)^g\epsilon^{((g-1)(r-2)+A)/(r-1)}, & A\equiv g-1\pmod{r-1},\\
0, & \text{otherwise}.
\end{cases}
$$

For the symplectic $R(u)$ of the homogeneous reconstruction at $\gamma$ on the genus-zero Frobenius manifold, the full theory is

$$
\widetilde W^{r,\epsilon}=R\cdot(T_R\cdot w),
\qquad T_R(u)=u\bigl(v_0-R(u)^{-1}v_0\bigr).
$$

Here $u$ is the formal loop variable. The translation $T_R$ belongs to the unit-preserving action and is distinct from the primary shift by $\gamma$.

## Depends on

- [Witten's class and the $r$-spin cohomological field theory](witten-class.md)
- [The genus-zero $r$-spin Frobenius manifold](primary-algebra.md)
- [Forgetting markings](../../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Givental's $R$-matrix and translation actions](../../cohfts-and-frobenius-manifolds/givental-r-matrix-and-translation-action-on-cohfts.md)
- [Semisimple degree-zero field theories](../../cohfts-and-frobenius-manifolds/topological-field-theory-and-semisimple-classification.md)

## Proof depends on

- [The genus-zero $r$-spin Frobenius manifold](primary-algebra.md)
- [Teleman's reconstruction theorem](../../cohfts-and-frobenius-manifolds/teleman-classification-of-semisimple-cohfts.md)
- [Givental's $R$-matrix and translation actions](../../cohfts-and-frobenius-manifolds/givental-r-matrix-and-translation-action-on-cohfts.md)

## Sources

- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, Definition 2.5, Theorem 2.7, Definition 2.8, §2.2.2, (2.27)–(2.30), and Lemma 4.5)][charbonnier2024shifted].

[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
