# Limits of real sequences

A real sequence $(x_n)_{n\ge1}$ converges to $a$ when, for each $\varepsilon>0$, every term from some index onward lies at distance less than $\varepsilon$ from $a$.

## Idea

The starting index may depend on the requested accuracy, but it must work for the entire remaining tail. One can also test convergence without guessing a limit: the Cauchy condition compares pairs of terms, and monotonicity turns convergence into a boundedness question.

## Statements

- [Convergence to a real limit](limit.md)
- [Convergence along tails in a pseudometric space](pseudometric-limit.md) — for positive integer indices and real values, the distance to $a$ is $|x_n-a|$.
- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Boundedness in a seminormed additive group](uniform-norm-bound.md) — for the range of a real sequence, the norm bound is $|x_n|\le B$ for every $n$.
- [Tails of a real sequence](tail.md)
- [Subsequences of a real sequence](subsequence.md)
- [The Cauchy condition for real sequences](cauchy.md)
- [Uniqueness of a Hausdorff limit](unique-limit.md) — real sequence limits use the Hausdorff real line and the proper filter of tails.
- [Boundedness of a convergent sequence](convergent-bounded.md) — with ordinary real distance this bounds the range of a convergent real sequence.
- [Boundedness of a Cauchy sequence](cauchy-bounded.md) — the real distance specializes the Cauchy bound to real sequences.
- [Bolzano–Weierstrass in a proper pseudometric space](bolzano-weierstrass.md) — take the space to be the real line and the bounded set to be the sequence’s range.
- [Squeeze theorem for limits in an order topology](squeeze.md) — the usual real order and the filter of tails give the squeeze lemma for real sequences.
- [Convergence and limits of tails](tail-convergence.md)
- [Limits along subsequences](subsequence-convergence.md)
- [Convergence criterion for monotone real sequences](monotone-convergence.md)
- [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md)
- [Least upper bounds under inclusion](least-upper-bounds-under-inclusion.md) — comparison of tail suprema.
- [Greatest lower bounds under inclusion](greatest-lower-bounds-under-inclusion.md) — comparison of tail infima.
- [Existence of the limit superior and limit inferior](limsup-liminf-existence.md)
- [Subsequences attaining the limit superior and limit inferior](limsup-liminf-subsequences.md)
- [Convergence criterion using the limit superior and limit inferior](limsup-liminf-convergence.md)
- [Convergence of a Cauchy family from a convergent reindexing](cauchy-reindexing.md)
- [Cauchy criterion for convergence on the real line](cauchy-convergence.md)

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §§2.1–2.4, pp. 51–85.
