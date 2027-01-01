# Reproduction number of app-based digital tracing

This page concerns a Markovian SIR epidemic with app-based digital contact tracing in a large population. It asks which number decides whether the limiting early-phase process can grow without bound, and so whether a large outbreak is possible.

In a homogeneously mixing population of size $n$, a Markovian SIR epidemic has contact rate $\beta$, natural recovery rate $\gamma$ and diagnosis rate $\delta$, so without tracing $R_0 = \beta/(\gamma+\delta)$. Each individual independently uses a tracing app with probability $\pi \in (0,1]$. When an infectious app-user is diagnosed, all app-using contacts (infector and infectees) are instantly traced, tested and isolated, and those who were infected trigger tracing among their own app-using contacts, and so on. The epidemic starts from one infective, and the final number infected is the total number of individuals ever infected in it.

The limit is the process $E_D$ that the epidemic approaches on finite time intervals as $n \to \infty$. In it, each alive (infectious) individual gives birth to app-users at rate $\beta\pi$ and to non-app-users at rate $\beta(1-\pi)$, and stops when it recovers (rate $\gamma$) or is diagnosed (rate $\delta$). When an app-user is diagnosed, all its app-using offspring and its app-using parent are diagnosed at the same time, and so on. Viewed in macro-individuals, $E_D$ is a two-type branching process: type 1 is an app-using component (a maximal transmission chain of app-users) and type 2 is a non-app-user. Its two-type next-generation matrix is $M = (m_{ij})_{i,j=1,2}$, where $m_{ij}$ is the expected number of type-$j$ offspring of one type-$i$ macro-individual. The limit is supercritical when it grows beyond all limits with positive probability.

**Theorem.** The limit is supercritical if and only if $R_D > 1$, where $R_D$ is the largest eigenvalue of the two-type next-generation matrix,

$$R_D = \frac{R_0(1-\pi)}{2} + \sqrt{\frac{(R_0(1-\pi))^2}{4} + f(\pi)\,R_0\,\pi}, \qquad f(\pi) = \frac{1-\pi}{2\pi\delta}\Bigl(\beta\pi - \gamma - \delta + \sqrt{(\beta\pi+\gamma+\delta)^2 - 4\beta\pi\gamma}\Bigr).$$

If $R_D > 1$, the final number infected tends to infinity with positive probability; if $R_D \le 1$, the final fraction infected tends to $0$ in probability.

## Remarks

The source's claims beyond the statement above. The source also treats combined digital and manual tracing, where a two-type branching process in traced components gives a threshold $R_{DM}$ whose mean-offspring matrix it computes numerically (Britton and Zhang 2025, Section 3.2 and Section 5).

## Sources

- Tom Britton and Dongni Zhang, "Epidemic models with digital and manual contact tracing", Advances in Applied Probability 57 (2025), 1430–1455, <https://doi.org/10.1017/apr.2025.15>; numbering as in arXiv:2211.12869: Section 3.1, Corollary 3.1 (threshold $R_D$ for digital tracing), Section 3.2 and Section 5.
