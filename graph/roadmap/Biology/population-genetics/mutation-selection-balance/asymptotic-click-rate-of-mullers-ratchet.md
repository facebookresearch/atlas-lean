# Asymptotic click rate of Muller's ratchet

Open problem: determine the asymptotic rate at which the least mutational load increases in Haigh's model of Muller's ratchet as the population size grows; Etheridge, Pfaffelhuber and Wakolbinger state that even in this simplest model a closed form for the rate remains elusive, and it is not known whether, or in which regimes, a heuristic prediction for it holds.

**Model.** Fix an integer $N\ge2$, a mutation rate $\lambda>0$ and a selection coefficient $s\in(0,1)$. A population of $N$ haploid asexual individuals evolves in discrete generations. An individual carries a load $k\in\{0,1,2,\dots\}$ of deleterious mutations and has fitness $(1-s)^k>0$. In each generation each of the $N$ offspring chooses its parent independently, with probability proportional to the parents' fitnesses, inherits the parent's load and adds an independent $\mathrm{Poisson}(\lambda)$ number of new mutations. There is no recombination, back mutation or compensatory mutation. Let $K_{\min}(t)$ be the least load in generation $t$; the ratchet clicks at $t$ when $K_{\min}(t+1)>K_{\min}(t)$.

**Rate.** The least load is nondecreasing and increases infinitely often almost surely. The rate of the ratchet is the long-run increase of the least load per generation,

$$R_N(\lambda,s)=\lim_{t\to\infty}\frac{K_{\min}(t)}{t},$$

whenever this limit exists almost surely and is deterministic.

**Parameter.** The source identifies

$$\gamma=\frac{N\lambda}{Ns\log(N\lambda)}$$

as the parameter that governs the speed of the ratchet. For $\gamma>0$ fixed and a sequence $\lambda_N\in(0,1]$ with $N\lambda_N\to\infty$, put $s_N=\lambda_N/(\gamma\log(N\lambda_N))$, which lies in $(0,1)$ for all large $N$.

**Question.** Determine the asymptotic behavior of $R_N(\lambda_N,s_N)$ as $N\to\infty$ for each fixed $\gamma>0$, including the existence of the almost-sure limit defining $R_N$.

## What would settle it

- A proof that the almost-sure limit $R_N(\lambda,s)$ exists, together with an explicit asymptotic equivalent of $R_N(\lambda_N,s_N)$, or of $\log R_N(\lambda_N,s_N)$, as $N\to\infty$, for every $\gamma>0$ and every admissible sequence $\lambda_N$.
- A partial answer gives the order of growth of $-\log R_N(\lambda_N,s_N)$ for $\gamma$ in a stated range, with proof.

## Status

Status (as of 2026-12-12): Open problem as posed by Etheridge, Pfaffelhuber and Wakolbinger (2009, §1 and §7 of arXiv:0709.2775v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In §1 the source writes that "even in the simplest mathematical models a closed form expression for the rate remains elusive", and in §7 that "the exact rate of Muller's ratchet remains elusive". Haigh (1978) introduced the model. The source's rescaling of a diffusion approximation for the size of the best class, its equation (5.8), "looks strongly mean reverting for all $\gamma<1$, which would seem to suggest that the ratchet will click only exponentially slowly in $(N\lambda)^{1-\gamma}$", that is $\log(-\log R_N)/\log(N\lambda_N)\to1-\gamma$; the source adds that the closer $\gamma$ is to $1$, the larger $N\lambda$ must be for this regime to apply. This is a heuristic, not a theorem. For biologically realistic values of $N\lambda$ the source gives, as a rule of thumb supported by simulations, that the transition from no clicks to a moderate rate of clicks occurs at around $\gamma=1/2$; this concerns finite $N\lambda$ and is not an asymptotic statement. Audiffren and Pardoux (2013) prove that a continuous-time model of the ratchet clicks in finite time almost surely, and Mariani, Pardoux and Velleret (2025) prove existence and uniqueness of a quasi-stationary distribution between clicks for diffusion models of the ratchet; neither gives the asymptotic rate.

## Depends on

- [Almost-sure repeated clicking of a finite mutation ratchet](muller-s-ratchet-model-and-almost-sure-clicking.md)

## Proof depends on

None.

## Expansion

A complete expansion breaks the problem into pages for: the existence of the almost-sure limit $R_N(\lambda,s)$ for fixed $N$, $\lambda$ and $s$ (via the Markov chain of loads relative to the least load); the asymptotics of $\log R_N(\lambda_N,s_N)$ for $\gamma$ in $(0,1/2)$; the same for $\gamma\in[1/2,1)$; and the regime $\gamma\ge1$, in which the source notes that its diffusion approximations for the best class break down. Each resulting page states an explicit asymptotic equivalent along the sequences $\lambda_N$, $s_N=\lambda_N/(\gamma\log(N\lambda_N))$.

## Sources

- John Haigh, "The accumulation of deleterious genes in a population: Muller's Ratchet", *Theoretical Population Biology* 14 (1978), 251–267. <https://doi.org/10.1016/0040-5809(78)90027-8>
- Alison M. Etheridge, Peter Pfaffelhuber and Anton Wakolbinger, "How often does the ratchet click? Facts, heuristics, asymptotics", in *Trends in Stochastic Analysis*, Cambridge University Press (2009), 365–390. <https://doi.org/10.1017/CBO9781139107020.016>; locators §1, §5 (equation (5.8)) and §7 follow the preprint arXiv:0709.2775v1, <https://arxiv.org/abs/0709.2775v1>
- Julien Audiffren and Etienne Pardoux, "Muller's ratchet clicks in finite time", *Stochastic Processes and their Applications* 123 (2013), 2370–2397. <https://doi.org/10.1016/j.spa.2013.02.008>
- Mauro Mariani, Etienne Pardoux and Aurélien Velleret, "Metastability between the clicks of Muller's ratchet", *Probability Theory and Related Fields* 192 (2025), 721–802. <https://doi.org/10.1007/s00440-025-01377-6>
