# The Euclidean Steinitz conjecture

For $d\ge1$ let $B_2^d$ be the closed Euclidean unit ball of $\mathbb R^d$. For $m\ge1$ let $\mathrm{ss}(B_2^d;m)$ be the smallest $t>0$ such that for each sequence $x_1,\dots,x_m\in B_2^d$ there are signs $\varepsilon_1,\dots,\varepsilon_m=\pm1$ with $\varepsilon_1x_1+\dots+\varepsilon_kx_k\in tB_2^d$ for $k=1,\dots,m$, and let $\mathrm{st}(B_2^d;m)$ be the smallest $t>0$ such that for each sequence $x_1,\dots,x_m\in B_2^d$ with $x_1+\dots+x_m=0$ there is a permutation $\pi$ of $\{1,\dots,m\}$ with $x_{\pi(1)}+\dots+x_{\pi(k)}\in tB_2^d$ for $k=1,\dots,m$. The *signed-series constant* and the *Steinitz constant* of $B_2^d$ are $\mathrm{ss}(B_2^d)=\sup_m\mathrm{ss}(B_2^d;m)$ and $\mathrm{st}(B_2^d)=\sup_m\mathrm{st}(B_2^d;m)$.

The *Euclidean Steinitz conjecture* asserts that

$$\mathrm{ss}(B_2^d)=O(d^{1/2})\quad\text{and}\quad\mathrm{st}(B_2^d)=O(d^{1/2})\qquad\text{as }d\to\infty.$$

## Depends on
Finite vector sequences, the Euclidean norm and its unit ball, signs, permutations and prefix sums.

## Remarks

Banaszczyk states both parts: "It is conjectured that ss(B₂ⁿ) = O(n^{1/2}) as n → ∞" (Section 2, "Signed series", (2.1)) and "It is conjectured that st(B₂ⁿ) = O(n^{1/2}) as n → ∞" (Section 3, "The Steinitz lemma: rearrangements of series", (3.1)), where $n$ is the dimension. Bárány states the second, for the Steinitz constant $S(B)$: "It has been conjectured that S(B₂ᵈ) = O(d^{1/2}). But even the much weaker S(B₂ᵈ) = o(d) estimate seems to be out of reach though quite a few mathematicians have tried." (Section 3, "The story of the Steinitz lemma").

**Known bounds.** The Steinitz lemma goes back to Steinitz: "The first complete proof, from 1913, is due to Steinitz" (Bárány, Section 2). For the unit ball $B$ of any norm on $\mathbb R^d$ and a finite set $V\subset B$ with sum zero, "there is an ordering $v_1, v_2, \dots, v_n$ of the elements of $V$ such that for all $k\in[n]$, $\sum_{i=1}^k v_i\in dB$" (Bárány, Theorem 2.1, whose proof is "due to Grinberg and Sevastyanov"); in Banaszczyk's words, "Grinberg and Sevast'janov [9] proved that st(U, U) ≤ n for all n ∈ ℕ and U ∈ 𝒦ₙ (3.2)". For signed series, "Bárány and Grinberg [5] obtained the bound ss(U, U) ≤ 2n − 1 for all U ∈ 𝒦ₙ", and "The inequality of Chobanyan implies that st(U, V; m) ≤ ss(U, V; m)" (Banaszczyk, Sections 2 and 3). In the plane, "In 1931 Bergström proved that S(B₂) = √5/2 for d = 2" (Bárány, Section 3). Banaszczyk proves that for vectors $x_1,\dots,x_m\in\mathbb R^n$ with $\|x_i\|_2\le1$ "there are signs ε₁, …, εₘ = ±1 such that ‖ε₁x₁ + ⋯ + εₖxₖ‖₂ ≤ C₁√n + C₂√(log m), k = 1, …, m, where C₁, C₂ are some numerical constants" (abstract), a bound that grows with the length $m$ of the sequence, and that "there are signs ε′₁, …, ε′ₘ = ±1 and a permutation π of {1, …, m} such that $\|\varepsilon'_1x_{\pi(1)}+\dots+\varepsilon'_kx_{\pi(k)}\|_2\le C'\sqrt n$, k = 1, …, m, where C′ is some other numerical constant" (abstract).

**A claimed resolution.** OpenAI's preprint "The Euclidean Steinitz–Bergström theorem" (September 24, 2026) states both parts with one absolute constant, for every sequence in the Euclidean unit ball of $\mathbb R^d$ and every zero-sum family there (its Theorems 1.1 and 1.2), and says that this "determines the Euclidean Steinitz constant up to absolute factors, S₂(d) = Θ(√d), and resolves the Euclidean Steinitz–Bergström conjecture" (abstract). The source is an unrefereed preprint.

## Sources

- W. Banaszczyk, "On series of signed vectors and their rearrangements", Random Structures & Algorithms 40(3) (2012), 301–316, <https://doi.org/10.1002/rsa.20373>: abstract; Section 2 ("Signed series"), the conjecture (2.1) and the bound of Bárány and Grinberg; Section 3 ("The Steinitz lemma: rearrangements of series"), the conjecture (3.1), the bound (3.2) of Grinberg and Sevast'janov, and Chobanyan's inequality.
- I. Bárány, "On the power of linear dependencies", in *Building Bridges*, Bolyai Society Mathematical Studies, Springer (2008), 31–45, <https://doi.org/10.1007/978-3-540-85221-6_1>: Theorem 2.1 and Section 3 ("The story of the Steinitz lemma").
- V. S. Grinberg and S. V. Sevast'yanov, "Value of the Steinitz constant", Functional Analysis and Its Applications 14 (1980), 125–126, <https://doi.org/10.1007/BF01086559>, as Banaszczyk and Bárány cite it.
- OpenAI, "The Euclidean Steinitz–Bergström theorem", preprint, September 24, 2026, abstract and Theorems 1.1 and 1.2, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026.pdf>.
