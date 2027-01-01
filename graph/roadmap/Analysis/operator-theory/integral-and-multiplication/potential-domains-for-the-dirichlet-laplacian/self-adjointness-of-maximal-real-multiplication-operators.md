# Self-adjointness of maximal real multiplication operators

**Theorem.** Let $d$ be a positive integer, let $\mu$ be a measure on $\mathbb R^d$, and let $a:\mathbb R^d\to\mathbb R$ be measurable. On the complex Hilbert space $H=L^2(\mathbb R^d,\mu)$, the multiplication operator $M_a f=af$ with domain $D(M_a)=\{f\in H:af\in H\}$ is self-adjoint.

Teschl’s argument in §2.2 is cited for a $\sigma$-finite measure with separable $L^2$. The extension to general measures is derived here: the cutoffs below are level sets of the multiplier and need not have finite measure.

## Proof

For each positive integer $n$, set $E_n=\{x:|a(x)|\le n\}$ and write $\mathbf{1}_{E_n}$ for its indicator. For any $f\in H$, the function $\mathbf{1}_{E_n}f$ belongs to $D(M_a)$ because $a$ is bounded by $n$ on $E_n$. The sets $E_n$ increase to $\mathbb R^d$, so dominated convergence gives $\mathbf{1}_{E_n}f\to f$ in $H$. Thus $D(M_a)$ is dense.

Since $a$ is real, moving it between the two arguments of the inner product shows that $M_a\subseteq M_a^*$, where $M_a^*$ is the Hilbert-space adjoint. For the reverse inclusion, take $h\in D(M_a^*)$ and set $g=M_a^*h$. In the adjoint identity $\langle h,M_a v\rangle=\langle g,v\rangle$, use $v=\mathbf{1}_{E_n}f$ for arbitrary $f\in H$. With the inner product conjugate-linear in its first argument, this gives

$$\int_{\mathbb R^d}\overline{\mathbf{1}_{E_n}(ah-g)}\,f\,d\mu=0.$$

The function $\mathbf{1}_{E_n}(ah-g)$ belongs to $H$, since $a$ is bounded on $E_n$. Taking it as $f$ gives its squared norm as zero. The countable union of the $E_n$ is all of $\mathbb R^d$, so $ah=g$ almost everywhere. Hence $h\in D(M_a)$ and $M_a h=M_a^*h$, proving the reverse inclusion.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, p. 66, density argument following (2.15); pp. 68–69, (2.22)–(2.27) and the conclusion for real multipliers in the stated $\sigma$-finite, separable setting.
