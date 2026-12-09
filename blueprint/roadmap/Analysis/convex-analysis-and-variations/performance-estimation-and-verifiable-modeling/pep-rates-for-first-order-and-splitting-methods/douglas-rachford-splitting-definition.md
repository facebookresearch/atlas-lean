# Douglas–Rachford splitting operator

For two maximally monotone operators $A, B \colon H \rightrightarrows H$ and step parameter $\gamma > 0$, the Douglas–Rachford operator $T_{\text{DR}} = \frac{1}{2}(I + R_{\gamma B} R_{\gamma A}) = I - J_{\gamma A} + J_{\gamma B}(2 J_{\gamma A} - I)$ finds zeros of $A + B$ by evaluating the resolvents of $A$ and $B$ separately.

Let $H$ be a real Hilbert space, let $A, B \colon H \rightrightarrows H$ be maximally monotone operators, and let $\gamma > 0$. Using the resolvents $J_{\gamma A}, J_{\gamma B}$ and reflected resolvents $R_{\gamma A} = 2 J_{\gamma A} - I$, $R_{\gamma B} = 2 J_{\gamma B} - I$, the **Peaceman–Rachford operator** $T_{\text{PR}}$ and **Douglas–Rachford operator** $T_{\text{DR}}$ are defined by

$$
T_{\text{PR}} := R_{\gamma B} \circ R_{\gamma A}, \qquad T_{\text{DR}} := \frac{1}{2}\bigl(I + R_{\gamma B} \circ R_{\gamma A}\bigr) = I - J_{\gamma A} + J_{\gamma B}(2 J_{\gamma A} - I).
$$

Equivalently, each Douglas–Rachford iteration $z^{k+1} = T_{\text{DR}}(z^k)$ writes in split form as

$$
x^{k+1} = J_{\gamma A}(z^k), \qquad y^{k+1} = J_{\gamma B}(2 x^{k+1} - z^k), \qquad z^{k+1} = z^k + y^{k+1} - x^{k+1}.
$$

If $z_\star \in \operatorname{Fix}(T_{\text{DR}})$, then $x_\star := J_{\gamma A}(z_\star)$ satisfies $0 \in (A + B)(x_\star)$, since $T_{\text{DR}}(z_\star) = z_\star$ implies $J_{\gamma A}(z_\star) = J_{\gamma B}(2 x_\star - z_\star)$, whence $\frac{z_\star - x_\star}{\gamma} \in A x_\star$ and $\frac{x_\star - z_\star}{\gamma} \in B x_\star$. Conversely, every $x_\star \in \operatorname{zer}(A + B)$ arises as $x_\star = J_{\gamma A}(z_\star)$ for a fixed point $z_\star := x_\star + \gamma a \in \operatorname{Fix}(T_{\text{DR}})$ where $a \in A x_\star$ and $-a \in B x_\star$ (note that not every $z$ with $J_{\gamma A}(z) \in \operatorname{zer}(A + B)$ is itself a fixed point of $T_{\text{DR}}$). The relaxed Douglas–Rachford iteration $T_{\text{DR}, \theta} = (1 - \theta) I + \theta R_{\gamma B} R_{\gamma A}$ interpolates between the identity ($\theta = 0$), Douglas–Rachford ($\theta = \frac{1}{2}$), and Peaceman–Rachford ($\theta = 1$).

## Depends on

- [Resolvent and Cayley operator of a maximally monotone operator](../function-and-operator-interpolation/resolvent-and-cayley-operator.md)
- [Firmly nonexpansive and averaged operators](../function-and-operator-interpolation/firmly-nonexpansive-and-averaged-operators.md)

## Proof depends on

- [Resolvent and Cayley operator of a maximally monotone operator](../function-and-operator-interpolation/resolvent-and-cayley-operator.md)
- [Minty bijection between maximally monotone and firmly nonexpansive operators](../function-and-operator-interpolation/minty-bijection-maximal-monotone-and-firmly-nonexpansive.md)

## Sources

- P.-L. Lions and B. Mercier, "Splitting algorithms for the sum of two nonlinear operators," *SIAM Journal on Numerical Analysis* 16(6):964–979, 1979, Section 2, [doi:10.1137/0716071](https://doi.org/10.1137/0716071).
- J. Eckstein and D. P. Bertsekas, "On the Douglas–Rachford splitting method and the proximal point algorithm for maximal monotone operators," *Mathematical Programming* 55(1–3):293–318, 1992, Section 3, [doi:10.1007/BF01581204](https://doi.org/10.1007/BF01581204).
