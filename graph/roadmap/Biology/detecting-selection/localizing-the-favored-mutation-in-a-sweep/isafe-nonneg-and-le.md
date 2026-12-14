# Bounds on window weights and iSAFE scores

Let $R$ be a binary matrix of $n$ sampled
haplotypes at the sites $1, \dots, S$ of a region, $W$ a set of windows (sets of sites) and $S_1$
a set of sites. Then every window weight $\alpha(w)$ and every iSAFE score is nonnegative, and if
$\Psi_{e,w} \le M$ for every $w \in W$, with $M \ge 0$, then $\mathrm{iSAFE}(e) \le M$. Here
$\Psi_{e,w} = \max\{\mathrm{SAFE}_w(e), 0\}$, $\mathrm{SAFE}_w(e)$ is the SAFE score of $e$ in the
haplotypes restricted to the sites of $w \cup \{e\}$, read as $0$ when there is none,
$\alpha(w) = \sum_{e' \in S_1} \Psi_{e',w} / \sum_{w' \in W} \sum_{e' \in S_1} \Psi_{e',w'}$ with
$0/0$ read as $0$, and $\mathrm{iSAFE}(e) = \sum_{w \in W} \Psi_{e,w}\, \alpha(w)$.

## Sources

- derived here, for the window weights and iSAFE scores of A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on PubMed Central (PMC6231406) (Online Methods, equations (4) and (5)).
