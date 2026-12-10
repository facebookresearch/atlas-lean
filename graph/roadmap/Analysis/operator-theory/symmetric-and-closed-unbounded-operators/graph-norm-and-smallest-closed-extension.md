# Graph-norm criterion for closedness, and the closure as the smallest closed extension

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, and give $\mathcal H^2=\mathcal H\oplus\mathcal H$ the norm $\|(\psi,\tilde\psi)\|=(\|\psi\|^2+\|\tilde\psi\|^2)^{1/2}$. An operator $A$ in $\mathcal H$ is a linear map $A\colon D(A)\to\mathcal H$ on a linear subspace $D(A)\subseteq\mathcal H$, with graph $\Gamma(A)=\{(\psi,A\psi):\psi\in D(A)\}$. The *graph norm* on $\Gamma(A)$ is the restriction of the norm of $\mathcal H^2$,

$$\|(\psi,A\psi)\|_{\Gamma(A)}=\big(\|\psi\|^2+\|A\psi\|^2\big)^{1/2}.$$

For operators $A$ and $B$, write $A\subseteq B$ when $D(A)\subseteq D(B)$ and $B\varphi=A\varphi$ for every $\varphi\in D(A)$.

1. $A$ is closed (its graph is closed in $\mathcal H^2$) if and only if $\Gamma(A)$ with the graph norm is complete, that is, a Hilbert space.
2. If $A$ is closable, its closure $\overline A$ is the smallest closed extension of $A$: $\overline A$ is closed, $A\subseteq\overline A$, and every closed operator $B$ in $\mathcal H$ with $A\subseteq B$ satisfies $\overline A\subseteq B$.

## Depends on

- [Closable operator and its closure](closable-operator-and-closure.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, p. 72 (the graph-norm characterization of closed operators, and the closure as the smallest closed extension), in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
