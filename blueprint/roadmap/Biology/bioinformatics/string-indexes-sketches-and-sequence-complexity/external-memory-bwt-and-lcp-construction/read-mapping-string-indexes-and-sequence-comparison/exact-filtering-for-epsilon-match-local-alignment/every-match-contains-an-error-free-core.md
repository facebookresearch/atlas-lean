# Every ε-match contains an error-free ε-core

This page asks whether every local alignment of bounded error rate and minimal length must contain a long run of consecutive matches, and how long a run can be guaranteed. That length is the seed length used to filter for such alignments without loss.

**ε-matches.** A pairwise local alignment of length $n$ is a sequence of $n$ columns, each a match or an error (substitution, insertion or deletion); its error rate is the number of error columns divided by $n$. For $\varepsilon > 0$ and a minimal length $n_0$, an *ε-match* is a local alignment with error rate at most $\varepsilon$ and length $n \ge n_0$.

**Seed length.** In the pigeonhole step of the proof of the lemma below, an ε-match of length $n$ has at most $\lfloor \varepsilon n \rfloor$ errors, hence at least $n - \lfloor\varepsilon n\rfloor$ match columns split into at most $\lfloor\varepsilon n\rfloor + 1$ error-free segments, so it contains an error-free segment of length at least

$$l(n,\varepsilon) = \left\lceil \frac{n - \lfloor \varepsilon n\rfloor}{\lfloor \varepsilon n \rfloor + 1} \right\rceil .$$

The function $n \mapsto l(n,\varepsilon)$ is sawtooth-shaped (not monotone), but its successive minima increase, so over all $n \ge n_0$ its minimum is

$$s_{\min} = \min\big(l(n_0,\varepsilon),\ l(n_1,\varepsilon)\big),$$

where $n_1$ is the smallest length greater than $n_0$ that allows one more error than $n_0$.

**ε-cores.** Score matches $+1$ and errors $p = 1 - 1/\varepsilon$. An *ε-core* of an ε-match is a segment of it whose score (matches $+1$, errors $p$) is at least $s_{\min}$. An ε-core may contain errors: an error-free segment of length $s_{\min}$ extended by one error column and enough further match columns still scores at least $s_{\min}$. Every error-free segment of length at least $s_{\min}$ is an ε-core, and the cores guaranteed by the lemma below are of this error-free kind.

**Lemma.** Every ε-match contains an error-free segment of length at least $s_{\min}$, hence at least one ε-core.

## Depends on

None.

## Proof depends on

None.

## Expansion

Errors spread evenly over the alignment minimize the longest error-free run, which gives the lemma. Setting a seed-and-extend aligner's word size to $s_{\min}$ gives the same lossless seeding guarantee.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, Definition and existence of ε-cores, Lemma 1, <https://doi.org/10.1186/1471-2105-12-S9-S15>, PMCID PMC3283304.
