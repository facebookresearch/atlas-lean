# Hardening, catching, and differential regression tests

In change-based software testing across a parent program $P$ and modified revision $P'$ with specification oracle $S$, a *hardening test* passes on the current version to guard against future faults, whereas a *catching (fault-revealing) test* witnesses an actual behavioral fault introduced in $P'$.

Let $I$ be a domain of inputs, $O$ a domain of observable outcomes, $\llbracket P \rrbracket, \llbracket P' \rrbracket : I \rightharpoonup O$ the semantics of the parent and changed versions, and $S \subseteq I \times O$ the intended input-output specification relation (with $S(x, o)$ meaning output $o$ is acceptable on input $x$). For a test input $x \in I$ with oracle verdict $V(P, x) \in \{\mathrm{pass}, \mathrm{fail}\}$:

- $x$ is a **hardening test** for $P$ if $V(P, x) = \mathrm{pass}$ (protecting against future regressions or mutant faults $M$ where $V(M, x) = \mathrm{fail}$);
- $x$ is a **catching regression test** for the change $P \to P'$ if $V(P, x) = \mathrm{pass}$ while $V(P', x) = \mathrm{fail}$ (or, under a differential oracle without explicit $S$, $\llbracket P \rrbracket(x) \neq \llbracket P' \rrbracket(x)$ with $(x, \llbracket P' \rrbracket(x)) \notin S$).

Given a nonempty finite set $M_{\mathrm{ne}}$ of non-equivalent mutants of $P$ ($|M_{\mathrm{ne}}| > 0$), the *mutation score* of a hardening test suite $T$ is $|\{m \in M_{\mathrm{ne}} : \exists x \in T,\; \llbracket m \rrbracket(x) \neq \llbracket P \rrbracket(x)\}| / |M_{\mathrm{ne}}|$, quantifying $T$'s fault-catching strength against future regressions.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Rothermel and M. J. Harrold, "Analyzing Regression Test Selection Techniques", *IEEE Transactions on Software Engineering* 22(8), 1996, pp. 529–551, [DOI 10.1109/32.536955](https://doi.org/10.1109/32.536955), Sections 2–3.
- Y. Jia and M. Harman, "An Analysis and Survey of the Development of Mutation Testing", *IEEE Transactions on Software Engineering* 37(5), 2011, pp. 649–678, [DOI 10.1109/TSE.2010.62](https://doi.org/10.1109/TSE.2010.62), Sections 2 and 3.
