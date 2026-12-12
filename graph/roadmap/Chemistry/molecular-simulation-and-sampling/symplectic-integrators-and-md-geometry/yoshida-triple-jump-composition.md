# Yoshida Fourth-Order Triple-Jump Composition

Composing a symmetric second-order method with itself at the three step fractions $\gamma_1 h$, $\gamma_0 h$, $\gamma_1 h$, where $\gamma_1=1/(2-2^{1/3})$, gives a symmetric method of order four; iterating raises any even order by two and preserves symplecticity.

Let $f:U\to\mathbb{R}^m$ be smooth on an open set $U$ and let $\Phi_h$ be a one-step method for $\dot y=f(y)$, smooth in $(h,y)$ near $h=0$, with $\Phi_0=\mathrm{id}$. Call $\Phi_h$ symmetric if $\Phi_h\circ\Phi_{-h}=\mathrm{id}$ for all small $h$, and of order $q$ if $\Phi_h(y)-\varphi_h(y)=O(h^{q+1})$ locally uniformly in $y$, where $\varphi_t$ is the exact flow. For an integer $k\ge 1$ put

$$
\gamma_1=\frac{1}{2-2^{1/(2k+1)}},\qquad \gamma_0=-\frac{2^{1/(2k+1)}}{2-2^{1/(2k+1)}},\qquad \Psi_h=\Phi_{\gamma_1 h}\circ\Phi_{\gamma_0 h}\circ\Phi_{\gamma_1 h}.
$$

These are the unique real solutions of $2\gamma_1+\gamma_0=1$ and $2\gamma_1^{2k+1}+\gamma_0^{2k+1}=0$. If $\Phi_h$ is symmetric of order $2k$, then $\Psi_h$ is symmetric of order at least $2k+2$. For $k=1$ this gives $\gamma_1=1/(2-2^{1/3})$ and $\gamma_0=-2^{1/3}/(2-2^{1/3})$ and turns a symmetric second-order method into a symmetric fourth-order method. If moreover $f=J^{-1}\nabla H$ and every $\Phi_h$ is a symplectic map, then every $\Psi_h$ is symplectic.

## Context

The triple-jump construction is the standard way to build higher-order symplectic and reversible molecular dynamics and celestial-mechanics integrators from velocity Verlet. Its negative middle coefficient illustrates the order barrier for positive splitting coefficients.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the local error of $\Phi_h$ as $\Phi_h(y)=\varphi_h(y)+h^{2k+1}C(y)+O(h^{2k+2})$. A Taylor expansion of the composition shows that $\Psi_h(y)=\varphi_h(y)+(2\gamma_1^{2k+1}+\gamma_0^{2k+1})h^{2k+1}C(y)+O(h^{2k+2})$ when $2\gamma_1+\gamma_0=1$, so the stated coefficients give order at least $2k+1$. Symmetry of $\Psi_h$ follows from the palindromic ordering and $\Phi_{-h}=\Phi_h^{-1}$, and a symmetric method has even order because its local error expansion in $h$ is odd, which upgrades the order to $2k+2$. Symplecticity follows because compositions of symplectic maps are symplectic. Needed sub-lemmas are the composition local-error expansion for smooth one-step maps, the even-order lemma for symmetric methods, and the closure of symplectic maps under composition.

## Sources

- H. Yoshida, Construction of higher order symplectic integrators, Phys. Lett. A 150 (1990) 262-268. [doi:10.1016/0375-9601(90)90092-3](https://doi.org/10.1016/0375-9601%2890%2990092-3)
- E. Hairer, C. Lubich, G. Wanner, Geometric Numerical Integration, 2nd ed., Springer Series in Computational Mathematics 31 (2006), Sections II.4 and V.3. [doi:10.1007/3-540-30666-8](https://doi.org/10.1007/3-540-30666-8)
