# The lattice of the root is a proper ideal of $\mathcal{O}$

Let $a, b, c \in \mathbb{Z}$
with $\gcd(a, b, c) = 1$, $a > 0$ and $D = b^2 - 4ac < 0$, let $\tau$ in the upper half-plane be a
root of $a\tau^2 + b\tau + c = 0$, and let $\mathcal{O} \subseteq \mathbb{C}$ be a subring whose
underlying set is $\mathbb{Z} + \mathbb{Z}\frac{D + \sqrt{D}}{2}$ ($\sqrt{D} = i\sqrt{|D|}$). Then
the endomorphism ring $\{\lambda \in \mathbb{C} : \lambda\Lambda \subseteq \Lambda\}$ of
$\Lambda = \mathbb{Z} + \mathbb{Z}\tau$ is $\mathcal{O}$.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 17, proof of Theorem 17.10 ("we must have n = a and O = [1, aτ]"). The comparison $a\tau = \frac{D + \sqrt{D}}{2} - \frac{D + b}{2}$ with `BinaryQuadraticForm.endomorphismRing_ofTau` is written out here.
