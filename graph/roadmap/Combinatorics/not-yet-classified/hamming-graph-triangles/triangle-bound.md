# Triangle counts for the binary Hamming graph

At strict threshold $d=r+1$, all three distances in a triangle are at most $r$, so at most
$\lfloor3r/2\rfloor$ coordinates are exceptional. The number of ordered triangles is at most
$B=2^n\sum_{j=0}^{\lfloor3r/2\rfloor}\binom nj3^j$, and the number of unordered triangles
(three-element cliques of distinct words) is at most $\lfloor B/6\rfloor$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91, asks for the binary bound summed through $3d/2$. Here strict threshold $d=r+1$ gives cutoff $\lfloor3r/2\rfloor$ for ordered triples and division by six for unordered triangles; no improved GV bound is asserted.
