# Generating function and asymptotics of lv1-shapes of k-noncrossing RNA structures

With the notation of the lv5-shape article ($k$-noncrossing, $\sigma$-canonical RNA structures, the core map $c$ collapsing each stack to one arc, ${\bf F}_k(z) = \sum_n f_k(2n,0) z^n$ the generating function of $k$-noncrossing matchings, $\rho_k = 1/(2k-2)$), the **lv1-shape** of a structure $\delta$ is obtained by taking the core, replacing every maximal segment of consecutive unpaired vertices by a single unpaired vertex, and relabeling. Unlike lv5-shapes, lv1-shapes keep the positions of unpaired regions, but not their lengths.

**Theorem 4.1.** Let $j_k(n,h)$ count lv1-shapes of length $n$ with $h$ arcs, ${\bf J}_k(z,u) = \sum_{n,h} j_k(n,h) z^n u^h$ and ${\bf J}_k(z) = {\bf J}_k(z,1)$. For $k \ge 2$,

$$ {\bf J}_k(z,u) = \frac{(1+z)(1+uz^2)}{uz^3 + 2uz^2 + 1}\, {\bf F}_k\!\left( \frac{(1+z)^2 (1+uz^2)\, u z^2}{(uz^3 + 2uz^2 + 1)^2} \right), $$

and for $2 \le k \le 9$, $j_k(n) \sim c'_k\, n^{-((k-1)^2 + (k-1)/2)} (\mu'_k)^{-n}$, where $\mu'_k$ is the minimal positive solution of $\frac{(1+z)^2(1+z^2) z^2}{(z^3 + 2z^2 + 1)^2} = \rho_k^2$.

**Theorem 4.2.** Let ${\sf lv}^1_{k,\sigma}(n)$ be the number of distinct lv1-shapes of all $k$-noncrossing, $\sigma$-canonical structures of length $n$. Its generating function is

$$ {\bf Lv}^1_{k,\sigma}(x) = \frac{(1+x)(1+x^{2\sigma})}{(1-x)(x^{2\sigma+1} + 2x^{2\sigma} + 1)}\, {\bf F}_k\!\left( \frac{(1+x)^2 x^{2\sigma} (1 + x^{2\sigma})}{(x^{2\sigma+1} + 2x^{2\sigma} + 1)^2} \right) - \frac{x}{1-x} - \frac{x}{1-x^2} \sum_{h \ge 1} j_k(2h,h)\, x^{2\sigma h}, $$

where $j_k(2h,h)$ counts the lv1-shapes with $h$ arcs and no unpaired vertex (the $k$-noncrossing cores that are perfect matchings of $2h$ vertices). For $k = 2$ the last sum vanishes, since every noncrossing perfect matching has a 1-arc. For $2 \le k \le 9$, $1 \le \sigma \le 10$, ${\sf lv}^1_{k,\sigma}(n) \sim c'_{k,\sigma}\, n^{-((k-1)^2 + (k-1)/2)} \chi_{k,\sigma}^{-n}$, with $\chi_{k,\sigma}$ the minimal positive solution of $\frac{(1+x)^2 x^{2\sigma}(1+x^{2\sigma})}{(x^{2\sigma+1} + 2x^{2\sigma} + 1)^2} = \rho_k^2$.

This page corrects the source's Theorem 4.2(a). The source's eq. (39) prints

$$ {\bf Lv}^1_{k,\sigma}(x) = \frac{(1+x)(1+x^{2\sigma})}{(1-x)(x^{2\sigma+1} + 2x^{2\sigma} + 1)}\, {\bf F}_k\!\left( \frac{(1+x)^2 x^{2\sigma} (1 + x^{2\sigma})}{(x^{2\sigma+1} + 2x^{2\sigma} + 1)^2} \right)^{n}, $$

with a stray exponent $n$ that the last display of its proof drops, and without the two subtracted terms. Its proof writes ${\sf lv}^1_{k,\sigma}(n) = \sum_{h=0}^{\lfloor n/2\sigma \rfloor} \sum_{s=2h}^{\min\{4h+1,\, n-2(\sigma-1)h\}} j_k(s,h)$, on the grounds that "we can inflate any structure by adding arcs into its stacks or duplicating isolated vertices without changing its lv1-shape"; so every shape is counted at every length $n \ge 2(\sigma-1)h + s$, the length of its minimal inducing structure. That holds only for shapes with an unpaired vertex. The empty shape ($h = 0$, $s = 0$) is induced only at $n = 0$, yet the $h = 0$ term $(j_k(0,0)+j_k(1,0)x)/(1-x) = (1+x)/(1-x)$ counts 2 shapes without arcs at every $n \ge 1$, where there is one; subtracting $x/(1-x)$ corrects this. A shape with $h \ge 1$ arcs and no unpaired vertex ($s = 2h$) is induced only by structures without unpaired vertices, hence only at the even lengths $n \ge 2\sigma h$, while the source counts it at every $n \ge 2\sigma h$; subtracting $x^{2\sigma h}\big(\frac{1}{1-x} - \frac{1}{1-x^2}\big) = \frac{x^{2\sigma h+1}}{1-x^2}$ for each such shape corrects this. For example, for $k = 3$, $\sigma = 1$ the core $(1,3),(2,4)$ is an lv1-shape of length 4 that no structure of length 5 induces; at $n = 5$ the corrected formula gives the 10 shapes that a direct enumeration finds, while the formula without the last term gives 11.

The corrections leave the asymptotics unchanged. The first has its only pole at $x = 1$. For the second, $0 \le j_k(2h,h) \le f_k(2h,0)$, so the sum converges for $|x| < \rho_k^{1/\sigma}$; and for $k \ge 3$, writing $\vartheta(x)$ for the left side of the equation defining $\chi_{k,\sigma}$, $x = \rho_k^{1/\sigma}$ and $y = x^{2\sigma} = \rho_k^2$ give $x \ge \rho_k > 3\rho_k^2 \ge y(2+x)$ (as $\rho_k \le 1/4$), hence $\vartheta(x) = y\,\frac{(1+x)^2(1+y)}{(1+2y+xy)^2} > y = \rho_k^2$, so $\chi_{k,\sigma} < \rho_k^{1/\sigma}$ and the corrections are analytic in a disc beyond the dominant singularity. The asymptotic clauses of both theorems are those of the source's (34) and (40), which print the growth factors as $\big({\mu'_k}^{-1}\big)^n$ and $\big(\chi_{k,\sigma}^{-1}\big)^n$ with exponent $-((k-1)^2+(k-1)/2)$, the form that its Proposition 1 (eq. (12)) gives; the page writes them as $(\mu'_k)^{-n}$ and $\chi_{k,\sigma}^{-n}$.

## Depends on

- [Generating function and asymptotics of lv5-shapes of k-noncrossing RNA structures](generating-function-of-lv5-shapes-of-k-noncrossing-structures.md)

## Expansion

The proof follows the lv5 case. An lv1-shape is a core in which every maximal unpaired segment has length one, so it is determined by an lv5-shape (its underlying matching after deleting unpaired vertices) together with the choice of which gaps carry a single unpaired vertex; the core condition restricts which gaps may stay empty. Encoding these choices turns the bivariate generating function of lv5-shapes, and through it ${\bf F}_k$, into the stated closed forms, with $u$ marking arcs. For induced shapes of fixed length, each shape arc is realized by a stack of at least $\sigma$ arcs and each isolated vertex by a nonempty unpaired segment. A shape with an isolated vertex is therefore induced at every length from its minimal one on, a shape without one only at even lengths. The asymptotics again come from Proposition 1: the inner algebraic function reaches the dominant singularity $\rho_k^2$ of ${\bf F}_k$ at a point where it is analytic, so only the exponential growth rate changes.

## Sources

- Christian M. Reidys, Rita R. Wang, "Shapes of RNA Pseudoknot Structures", Journal of Computational Biology 17 (2010), 1575–1590, <https://doi.org/10.1089/cmb.2010.0006>. Published version of arXiv:0906.3999, cited next; locators there refer to the arXiv version.
- Christian M. Reidys, Rita R. Wang, "Shapes of RNA pseudoknot structures", arXiv (2009). Section 4, Theorems 4.1 and 4.2. <https://doi.org/10.48550/arXiv.0906.3999>
