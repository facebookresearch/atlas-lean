# Sen's operator of a C-representation

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension with $\Gamma$, $\Gamma_r$, $K_r$, $\gamma$, $\gamma_r$ as on [Tate's normalized traces](tate-normalized-traces.md), and $W$ a $C$-representation of $G$ of dimension $d$. Let $W_r$, $W_\infty = K_\infty \otimes_{K_r} W_r$ and the basis $e_1, \dots, e_d$ be as on [Sen's almost étale descent and decompletion](sen-decompletion.md), with cocycle $\sigma \mapsto U_\sigma$, $U_\sigma \in \mathrm{GL}_d(K_r)$ and $v(U_\sigma - 1) > c_1 + c_2$ for $\sigma \in \Gamma_r$. For $\sigma \in \Gamma_r$ the series $\log U_\sigma = \sum_{k \ge 1} (-1)^{k-1}(U_\sigma - 1)^k/k$ converges in $\mathrm{M}_d(K_r)$. For $\sigma \in \Gamma$ let $\log \sigma \in \mathbb{Z}_p$ be the unique $a$ with $\sigma = \gamma^a$, and for $g \in G$ let $\log g = \log(g|_{K_\infty})$. **Sen's operator** $\Theta = \Theta_W$ is the endomorphism of $W_r$ whose matrix in $e_1, \dots, e_d$ is

$$\Theta = \frac{\log U_{\gamma_r}}{\log(\gamma_r)} = \frac{\log U_\sigma}{\log \sigma} \qquad (\sigma \in \Gamma_r,\ \sigma \ne 1),$$

extended by linearity to $W_\infty$ and to $W = C \otimes_{K_\infty} W_\infty$. Then:

1. $\Theta$ is the unique $K_\infty$-linear endomorphism of $W_\infty$ such that every $\omega \in W_\infty$ has an open subgroup $\Gamma_\omega$ of $\Gamma$ with $\sigma(\omega) = \exp(\log(\sigma)\Theta)(\omega)$ for all $\sigma \in \Gamma_\omega$ (4.17). In particular $\Theta$ does not depend on the choice of $r$, $W_r$ or the basis.
2. For $\omega \in W_\infty$ and $\sigma \in \Gamma$, $\sigma \ne 1$, with $t \to 0$ $p$-adically in $\mathbb{Z}_p$,

    $$\Theta(\omega) = \frac{1}{\log \sigma}\lim_{t \to 0} \frac{\sigma^t(\omega) - \omega}{t} = \lim_{t \to 0} \frac{\gamma^t(\omega) - \omega}{t},$$

    so $\Theta$ commutes with $\Gamma$ on $W_\infty$ and with $G$ on $W$.
3. For $\omega \in W_\infty$, $\Theta(\omega) = 0$ if and only if the $\Gamma$-orbit of $\omega$ is finite, that is, the stabilizer of $\omega$ is open in $\Gamma$.
4. For $C$-representations $W$, $W'$ of $G$:
    1. $\Theta_{W \oplus W'} = \Theta_W \oplus \Theta_{W'}$;
    2. $\Theta_{W \otimes W'} = \Theta_W \otimes 1 + 1 \otimes \Theta_{W'}$;
    3. $\Theta_{\operatorname{Hom}(W, W')}(f) = f \circ \Theta_W - \Theta_{W'} \circ f$;
    4. $\Theta_{W'} = \Theta_W|_{W'}$ if $W'$ is a subrepresentation.
5. $W_\infty$ has a $K_\infty$-basis in which the matrix of $\Theta$ has entries in $K$. The $K$-span of such a basis is stable under an open subgroup of $\Gamma$.

## Depends on

- [Sen's almost étale descent and decompletion](sen-decompletion.md), for $W_r$, $W_\infty$, the basis and the cocycle $U$
- [Tate's normalized traces](tate-normalized-traces.md), for $K_\infty$, $\Gamma$, $\gamma$ and $\Gamma_r$

## Proof depends on

- [Sen's almost étale descent and decompletion](sen-decompletion.md), for the existence of the basis with $U_\sigma \in \mathrm{GL}_d(K_r)$ near $1$ on $\Gamma_r$, which defines $\Theta$, and for $W_\infty = K_\infty \otimes_{K_r} W_r$ and $C \otimes_{K_\infty} W_\infty = W$, which extend $\Theta$
- the $p$-adic logarithm and exponential series on matrices: $U_{\gamma_r^a} = U_{\gamma_r}^a$ gives $\log U_\sigma/\log\sigma = \log U_{\gamma_r}/\log\gamma_r$ on $\Gamma_r$ (4.15), and $\exp(\log U) = U$ for $U$ close enough to $1$, applied to $U_\sigma$ for $\sigma \in \Gamma_\omega \subseteq \Gamma_r$ in the proof of clause 1 (Fontaine–Ouyang work on $\Gamma_r$, where only $v(U_\sigma - 1) > c_1 + c_2$ is recorded, so $\Gamma_\omega$ may have to be shrunk)
- for clause 5: $\sigma\Theta = \Theta\sigma$ makes $\Theta$ and $\sigma(\Theta)$ similar, so the invariant factors of $\Theta$ lie in $K_\infty^\Gamma = K$, and rational canonical form over $K$ (Proposition 4.38); clause 4 (3) uses the first-order Taylor expansion of $\sigma^t f(\sigma^{-t}\omega)$ at $t = 0$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4: the logarithm (4.14), p. 101; Definition 4.30 and (4.15), Definition 4.31 ((4.16), written "for any $\sigma \in \Gamma_r$", where $\sigma = 1$ must be excluded since $\log 1 = 0$), Remark 4.32 (for the cyclotomic $\mathbb{Z}_p$-extension $\log$ may be replaced by $\log \chi$), and Theorem 4.33 with its proof, p. 102; Corollaries 4.34 ((4.18)), 4.35 and 4.36 with proofs, Example 4.37 ($\Theta$ is multiplication by $i$ on a one-dimensional representation with $\sigma(e) = \chi(\sigma)^i e$), Proposition 4.38 with its proof and Remark 4.39, p. 103.
