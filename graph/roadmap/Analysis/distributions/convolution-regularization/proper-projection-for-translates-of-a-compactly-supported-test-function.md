# Proper projection for translates of a compactly supported test function

**Lemma (Dyatlov, equation (6.11)).** Let $k\in C_c^\infty(\mathbb R^n;\mathbb C)$ and put $\psi(x,y)=k(x-y)$ for $x,y\in\mathbb R^n$. The projection $\pi_x(x,y)=x$ is proper on $\operatorname{supp}\psi$: for every compact $K\subseteq\mathbb R^n$,

$$
\pi_x^{-1}(K)\cap\operatorname{supp}\psi
=\{(x,y)\in\mathbb R^n\times\mathbb R^n:x\in K,\ x-y\in\operatorname{supp}k\}
$$

is compact.

## Depends on

- [Of Is Test Function On](../spaces-of-test-functions/of-is-test-function-on.md)

## Proof

In the coordinates $(x,z)=(x,x-y)$, the kernel is independent of $x$ and equals $k(z)$, so its support in these coordinates is $\mathbb R^n\times\operatorname{supp}k$. Over $K$, the displayed set is therefore the image of the compact product $K\times\operatorname{supp}k$ under the continuous map $(x,z)\mapsto(x,x-z)$.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=69), 1 December 2026, §6.1.1, proof of Theorem 6.4, equation (6.11), p. 69.
