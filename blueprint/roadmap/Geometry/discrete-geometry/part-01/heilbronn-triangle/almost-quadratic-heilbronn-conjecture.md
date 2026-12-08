# The almost-quadratic Heilbronn conjecture

For a finite set $P\subset[0,1]^2$ of at least three points let $\Delta(P)$ be the least area of a triangle whose vertices are three pairwise distinct points of $P$ (so $\Delta(P)=0$ if three of its points are collinear), and for $N\ge3$ let $\Delta(N)$ be the largest value of $\Delta(P)$ over all $N$-point sets $P\subset[0,1]^2$.

The *almost-quadratic Heilbronn conjecture* asserts that for every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that $\Delta(N)\le C_\varepsilon N^{-2+\varepsilon}$ for every $N\ge3$.

## Remarks

**The source's formulation.** Zakharov: "Even though Heilbronn's conjecture turned out false, many believe (including Szemerédi [1, 7]) that it is 'almost' true: $\Delta(N)\leqslant C_\varepsilon N^{-2+\varepsilon}$ for any $\varepsilon>0$." (Section 3), and later "we are still very far from the conjectured $\Delta(N)\lesssim N^{-2+o(1)}$" (Section 6). His $\Delta(P)$ is "the minimal area of a triangle spanned by three pairwise distinct points of $P$ (in particular, if $pqr$ are collinear, then $\Delta(P)=0$)", and $\Delta(N)=\max_P\Delta(P)$ over all sets $P$ of size $N$ in the unit square (Section 1).

**Heilbronn's original conjecture and its disproof.** "Heilbronn conjectured that a much stronger bound ought to hold: among any $N$ points in the unit square there exists a triangle of area at most $CN^{-2}$ for some absolute constant $C$ (that is, that $\Delta(N)\leqslant CN^{-2}$ holds)" (Zakharov, Section 1). Komlós, Pintz and Szemerédi disproved it; in Zakharov's words, they "showed that there exists a collection of $N$ points in $[0,1]^2$ with all triangles having area at least $\Delta(N)\geqslant\frac{c\log N}{N^2}$" (Section 2).

**Known bounds.** Below, the bound of Komlós, Pintz and Szemerédi above. Above, Cohen, Pohoata and Zakharov prove: "For any $\varepsilon>0$, every set of $n$ points in the unit square contains a triangle of area $\Delta\lesssim_\varepsilon n^{-7/6+\varepsilon}$." (Theorem 1.8).

**An unrefereed claim.** An unrefereed preprint by OpenAI claims the opposite of the conjecture: "There are absolute constants $\eta, c_1>0$ such that, for every sufficiently large integer $n$, one can choose $n$ points in the unit square so that every triangle they determine has area at least $c_1n^{-2+\eta}$. Thus the almost $n^{-2}$ upper-bound formulation of Heilbronn's triangle problem is false." (Abstract).

## Sources

- Dmitrii Zakharov, "Small triangles", *Journal of the London Mathematical Society* 113(3) (2026), e70447, Sections 1–3 and 6, <https://doi.org/10.1112/jlms.70447>.
- János Komlós, János Pintz, Endre Szemerédi, "A lower bound for Heilbronn's problem", *Journal of the London Mathematical Society* (2) 25 (1982), 13–24, <https://doi.org/10.1112/jlms/s2-25.1.13>. Its lower bound is quoted from Zakharov, Section 2.
- Alex Cohen, Cosmin Pohoata, Dmitrii Zakharov, "Lower bounds for incidences", *Inventiones mathematicae* 240(3) (2025), 1045–1118, <https://doi.org/10.1007/s00222-025-01331-2>. The refereed version of the manuscript cited next. Locators and quotations are those of that manuscript.
- Alex Cohen, Cosmin Pohoata, Dmitrii Zakharov, "Lower bounds for incidences", authors' manuscript in the NSF Public Access Repository, Section 1.3, Theorem 1.8, <https://par.nsf.gov/servlets/purl/10587111>; also arXiv:2409.07658.
- OpenAI, "A power improvement in the Heilbronn triangle lower bound", preprint (25 September 2026), Abstract, <https://www.emergentmind.com/openai-math-explorer/papers/344.pdf>. The source is an unrefereed preprint.
