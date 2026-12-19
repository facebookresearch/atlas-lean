# Possibly transmitted view of a domain

Let $M$ be a deterministic state-observed machine with action set $A$ and domain set $D$, as in [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md). Fix $v\in D$ and $\alpha\in A^*$. Use distinct tags for actions and observations in the view $\mathrm{view}_v(\alpha)$.

The **possibly transmitted view** $\mathrm{tview}_v(\alpha)$ cuts this view off just after the last action of $v$, excluding the observation that follows that action. In symbols, if $\alpha=\beta a\gamma$ with $\mathrm{dom}(a)=v$ and $\gamma$ containing no action of $v$, then

$$
\mathrm{tview}_v(\alpha)=\mathrm{view}_v(\beta)\,a.
$$

By convention the result is the empty word if $v$ has not acted, including when $\alpha$ is empty. Observations alone do not end such a prefix.

## Depends on

- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)

## Proof depends on

None.

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §II.F, PDF p. 8, definition before Proposition 1 (the cutoff). The tags and empty case specify the conventions used here.
- K. Engelhardt, R. van der Meyden and C. Zhang, [*Intransitive Noninterference in Nondeterministic Systems*](https://cgi.cse.unsw.edu.au/~meyden/research/ccs12.pdf), ACM CCS 2012, authors' copy, §2, PDF pp. 2–3, view of a singleton on a run (the observation in the successor state). This is the view convention of the linked definition; the displayed view recursion in Eggert et al., §II.F, instead prints the preceding state.
