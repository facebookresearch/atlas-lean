# Natarajan's cardinality bound for multiclass classes on finite domains

Let $X$ be a finite set, $\beta$ a finite set of $k \ge 1$ labels and $C$ a set of functions $X \to \beta$ with Natarajan dimension $d$. Then

$$
|C| \le |X|^{d}\, k^{2d}.
$$

For $k = 2$ this recovers the corresponding consequence of Sauer's lemma for binary classes.

## Proof sketch

For a nonempty domain, apply the [Natarajan lemma](../natarajan-dimension-and-the-natarajan-lemma/natarajan-lemma.md) to the sample $s = X$: a class of Natarajan dimension $d$ N-shatters no set of $d + 1$ points, and the restrictions of $C$ to $X$ are the members of $C$, so the lemma gives $|C| \le |X|^d k^{2d}$. The lemma needs a nonempty sample, so an empty domain is treated directly: there is exactly one function $X \to \beta$, so $|C| \le 1$, and $d = 0$, so the right side is $0^0 k^0 = 1$ (with the convention $0^0 = 1$).

## Depends on

- [Natarajan dimension at most d](../natarajan-dimension-and-the-natarajan-lemma/ndim-le.md)
- [Natarajan's lemma](natarajans-lemma.md)

## Proof depends on

- [Natarajan lemma](../natarajan-dimension-and-the-natarajan-lemma/natarajan-lemma.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014.
- B. K. Natarajan, "On Learning Sets and Functions", Machine Learning, 1989.
