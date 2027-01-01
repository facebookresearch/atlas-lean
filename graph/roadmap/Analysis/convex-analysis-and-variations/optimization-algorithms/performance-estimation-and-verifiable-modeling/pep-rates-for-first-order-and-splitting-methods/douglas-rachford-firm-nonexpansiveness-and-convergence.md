# Firm nonexpansiveness and convergence of Douglas–Rachford splitting

For any two maximally monotone operators $A, B$ on a real Hilbert space $H$ and $\gamma > 0$, the Douglas–Rachford operator $T_{\text{DR}}$ is firmly nonexpansive; whenever $\operatorname{zer}(A + B) \neq \emptyset$, the iterates $z^k$ converge weakly to a fixed point $z_\star$ and the shadow iterates $x^k = J_{\gamma A}(z^k)$ converge weakly to a zero of $A + B$.

Let $H$ be a real Hilbert space, let $A, B \colon H \rightrightarrows H$ be maximally monotone operators with $\operatorname{zer}(A + B) := \{x \in H : 0 \in Ax + Bx\} \neq \emptyset$, and let $\gamma > 0$. Consider $z^{k+1} = T_{\text{DR}}(z^k)$ and $x^k = J_{\gamma A}(z^k)$ for $k \ge 0$. Then:

1. **Firm nonexpansiveness:** Because $R_{\gamma A}$ and $R_{\gamma B}$ are nonexpansive on $H$, their composition $R_{\gamma B} \circ R_{\gamma A}$ is nonexpansive, and therefore $T_{\text{DR}} = \frac{1}{2}(I + R_{\gamma B} R_{\gamma A})$ is firmly nonexpansive on $H$.
2. **Fejér monotonicity and residual decay:** For every fixed point $z_\star \in \operatorname{Fix}(T_{\text{DR}})$, $\|z^{k+1} - z_\star\|^2 + \|z^{k+1} - z^k\|^2 \le \|z^k - z_\star\|^2$, so $\sum_{k=0}^{\infty} \|z^{k+1} - z^k\|^2 \le \|z^0 - z_\star\|^2 < \infty$ and $\min_{0 \le k < N} \|z^{k+1} - z^k\|^2 \le \frac{1}{N}\|z^0 - z_\star\|^2$.
3. **Weak convergence:** The sequence $(z^k)$ converges weakly to a fixed point $z_\star \in \operatorname{Fix}(T_{\text{DR}})$, and $(x^k)$ converges weakly to $x_\star = J_{\gamma A}(z_\star) \in \operatorname{zer}(A + B)$ (in finite dimensions, both converge strongly).

Proof uses the Minty bijection for nonexpansiveness of $R_{\gamma A}, R_{\gamma B}$, firm nonexpansiveness for Fejér monotonicity, and Opial's lemma together with weak-strong closedness of maximally monotone graphs (Svaiter 2011 / Bauschke–Combettes Theorem 26.11).

## Depends on

- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)
- [Minty bijection between maximally monotone and firmly nonexpansive operators](../function-and-operator-interpolation/minty-bijection-maximal-monotone-and-firmly-nonexpansive.md)

## Proof depends on

- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)
- [Minty bijection between maximally monotone and firmly nonexpansive operators](../function-and-operator-interpolation/minty-bijection-maximal-monotone-and-firmly-nonexpansive.md)
- [Firmly nonexpansive operators](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-operators.md)
- [Averaged operators](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/averaged-operators.md)
- [Firm nonexpansiveness through the complementary operator](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/firm-nonexpansiveness-through-the-complementary-operator.md)
- [Firmly nonexpansive operators are the 1/2-averaged operators](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-iff-half-averaged.md)

## Sources

- P.-L. Lions and B. Mercier, "Splitting algorithms for the sum of two nonlinear operators," *SIAM Journal on Numerical Analysis* 16(6):964–979, 1979, Theorem 1, [doi:10.1137/0716071](https://doi.org/10.1137/0716071).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 26.11, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
