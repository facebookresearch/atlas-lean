# Boundary-angle representatives of real solution lines

**Lemma (Teschl, (9.45) and the proof of Lemma 9.24).** Let $\tau$ be a real Sturm–Liouville expression on $(a,b)$, with $a$ regular and $b$ limit point. Write $pu'$ for the quasi-derivative, where $p$ is the leading coefficient, and fix a real energy $\lambda$. For $\beta\in[0,\pi)$ let $s_\beta(\lambda,\cdot)$ solve $\tau u=\lambda u$ with left data $(u(a),(pu')(a))=(\sin\beta,\cos\beta)$. Every real solution line is spanned by $s_\beta(\lambda,\cdot)$ for exactly one such $\beta$. In particular, every nonzero sequentially subordinate solution at $b$ is a scalar multiple of one of these representatives, even if the original solution is complex-valued.

The left data identify a real solution line with a line in $\mathbb R^2$. The vectors $(\sin\beta,\cos\beta)$ run through these lines once, since opposite unit vectors represent the same line. For the real-representative assertion following (9.92), write $\|\cdot\|_{(a,x)}$ for the truncated weighted $L^2$ norm. If $u$ is sequentially subordinate, choose an independent solution $v$ and a sequence $x_j\uparrow b$ along which $\|u\|_{(a,x_j)}/\|v\|_{(a,x_j)}\to0$. Both $\Re u$ and $\Im u$ are real solutions at $\lambda$, and each has truncated norm at most $\|u\|_{(a,x_j)}$, so both ratios against $v$ tend to zero along that same sequence. If the two parts were real-linearly independent, they would span the complex solution space over $\mathbb C$, and the fixed coefficients of $v$ in this basis would bound $\|v\|_{(a,x_j)}$ by a constant multiple of $\|u\|_{(a,x_j)}$. This contradicts the witnessing ratio. Thus the two parts are real-linearly dependent, and $u$ is a complex scalar multiple of a nonzero real solution.

## Depends on

- [Endpoint normalization of the Weyl solution](endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](truncated-norms-and-sequential-subordinacy.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=255), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, initial conditions (9.45), p. 234; §9.5, (9.92) and the discussion following it, and the opening of the proof of Lemma 9.24, p. 243.
