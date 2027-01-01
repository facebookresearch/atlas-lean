# One pass of $SC_{[321]}$ on superimposed increasing runs

Let $n \in \mathbb{N}$ and $1 \le m < \lceil (2n-1)/3 \rceil = \lfloor (2n+1)/3 \rfloor$ (which forces $n \ge 3$). Then the cyclic avoidance machine
$SC_{[321]}$ maps the superimposition $\mathrm{si}((1, \dots, m), (m+1, \dots, n))$ to
$\mathrm{si}((1, \dots, m+1), (m+2, \dots, n))$.

## Sources

- Alex Zhan and Stella Bie, *Cyclic-Pattern-Avoiding Stacks*, INTEGERS 26 (2026), Article A15, Lemma 3.

The source assumes $n \ge 4$; the case $n = 3, m = 1$ (and vacuous $n \le 2$) is derived here.
