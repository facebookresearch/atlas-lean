# Conjecture3 holds

Let $a(1) = 1$, $a(2) = 2$ and

$$a(n+2) = a(n+1) + \left\lfloor \frac{2\,a(n+1)\,a(n)}{a(n+1) + a(n)} \right\rfloor \quad (n \ge 1),$$

so that each term is the previous term plus the floor of the harmonic mean of the two previous terms. Then

$$\frac{a(n+1)}{a(n)} \to \sqrt 3 \quad (n \to \infty).$$

## Remarks

**The source's question.** The On-Line Encyclopedia of Integer Sequences, A114831, "Each term is previous term plus floor of harmonic mean of two previous terms.", entry by Jonathan Vos Post (19 February 2006), asks in a comment: "What is this sequence, asymptotically?" (the second `%C` line, revision #21 of 16 February 2025). The entry starts the sequence with "a(1) = 1, a(2) = 2" (the `%F` line), with first terms 1, 2, 3, 5, 8, 14, 24, 41, 71, 122. The statement above answers that question for the ratio of consecutive terms.

## Sources

- The On-Line Encyclopedia of Integer Sequences, A114831, <https://oeis.org/A114831>, revision #21 (16 February 2025): its name, its `%F` line for $a(1)$ and $a(2)$, and its comment "What is this sequence, asymptotically?"; entry by Jonathan Vos Post, 19 February 2006.
