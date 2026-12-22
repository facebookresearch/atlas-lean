# One critical instance suffices for oblivious chase termination

Let $\Sigma$ be a finite relational signature and $\mathcal T$ a finite set of tuple-generating dependencies over $\Sigma$ whose atoms contain neither equality nor constants. Let $D_\Sigma$ have domain $\{a\}$, with each $k$-ary relation symbol interpreted by the full relation $\{a\}^k$. The oblivious chase for $\mathcal T$ terminates on every finite instance over $\Sigma$ if and only if it terminates on $D_\Sigma$.

## Depends on

- [Oblivious and semi-oblivious chase termination](oblivious-and-semi-oblivious-chase.md)

## Proof depends on

None.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", ICALP 2014, Part II, doi:10.1007/978-3-662-43951-7_25; arXiv:1401.4840v2, Section 3.1, Lemma 3, p. 6.
