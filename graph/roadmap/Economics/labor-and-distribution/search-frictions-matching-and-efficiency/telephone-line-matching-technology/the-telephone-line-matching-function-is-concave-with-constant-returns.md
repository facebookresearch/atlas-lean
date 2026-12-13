
# The telephone-line matching function is concave with constant returns

Let $\Phi(a, b) = ab/(a + b)$ for $a, b > 0$, so that [the telephone-line matching rate](the-telephone-line-matching-rate.md) is $m = p\, \Phi(\alpha u, \gamma v)$. Then:

1. $\Phi$ is increasing and concave in each argument, and homogeneous of degree one;
2. consequently $m$ is increasing and concave in each of $u$, $v$, $\alpha$ and $\gamma$, and has constant returns to scale in $(u, v)$;
3. the matching rate tends to $0$ as $u \to 0$ or $v \to 0$; and the contact rate $\Phi(\alpha u, \gamma v)$ tends to the application rate $\alpha u$ as $v \to \infty$ and to the processing rate $\gamma v$ as $u \to \infty$.

## Depends on

- [The telephone-line matching rate](the-telephone-line-matching-rate.md)

## Proof depends on

The proof is elementary; it cites no outside theorem.

*Part 1.* $\partial_a \Phi = b^2/(a + b)^2 > 0$, and symmetrically for $b$. For homogeneity, $\Phi(\lambda a, \lambda b) = \lambda \Phi(a, b)$. For concavity, minimizing the quadratic $t^2 a + (1 - t)^2 b$ over $t \in \mathbb R$ gives the minimizer $t = b/(a + b)$, so

$$\Phi(a, b) = \min_{t \in [0, 1]} \bigl( t^2 a + (1 - t)^2 b \bigr),$$

a pointwise minimum of functions linear in $(a, b)$, and hence concave.

*Part 2.* Compose with the linear maps $(u, v) \mapsto (\alpha u, \gamma v)$ and $(\alpha, \gamma) \mapsto (\alpha u, \gamma v)$, and multiply by $p > 0$.

*Part 3.* $\Phi(a, b) = a \cdot b/(a + b) \le a$, and symmetrically $\Phi(a, b) \le b$. As $b \to \infty$, $b/(a + b) \to 1$, so $\Phi(a, b) \to a$; symmetrically as $a \to \infty$.

## Sources
- M. Stevens, "New microfoundations for the aggregate matching function", *International Economic Review* 48(3):847–868, 2007, <https://doi.org/10.1111/j.1468-2354.2007.00447.x> (version read: the published article, hosted by the Research Institute of Industrial Economics (IFN), <http://ifn.itrak.se/storage/cms/94cf333ec71e4993a89bddd8da2ec713/ca150ebeebd64a77a4b1ac5d2fe6c497/pdf/6C015A1714399E21245F0B663E5960CCAC1862DD/Stevens%20IER%202007.pdf>): Section 2.3, the properties of the matching function (9) stated after the proof of Proposition 1 (pp. 854–855). The source also notes that $m$ decreases in the reservation productivity $z$ through $p(z)$; this page takes $p$ as given.
