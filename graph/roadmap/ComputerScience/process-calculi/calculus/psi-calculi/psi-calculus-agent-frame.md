# Frame of a psi-calculus agent

Fix valid psi-calculus parameters. The frame $\mathcal{F}(P)$ of an agent $P$ is defined recursively on the agent syntax. Agents and frames are taken up to alpha-equivalence.

- For an assertion $\Psi$, the agent $(\!\mid\Psi\mid\!)$ has the frame with assertion $\Psi$ and no binders.
- For agents $P$ and $Q$, $\mathcal{F}(P\mid Q)=\mathcal{F}(P)\otimes\mathcal{F}(Q)$, using frame composition with fresh binders.
- For a name $a$, $\mathcal{F}((\nu a)P)=(\nu a)\mathcal{F}(P)$, with $a$ added as the outermost binder of the frame.
- The inactive agent $\mathbf{0}$, an input prefix, an output prefix, a case, and a replication each have the binder-free frame of the unit assertion $\mathbf{1}$.

## Depends on

- [Valid psi-calculus parameters](valid-psi-calculus-parameters.md)
- [Psi-calculus frames and their entailment](psi-calculus-frame.md)
- [Syntax of psi-calculus agents](psi-calculus-agent-syntax.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", *Logical Methods in Computer Science* 7(1:11) (2011), 1–44, doi:[10.2168/LMCS-7(1:11)2011](https://doi.org/10.2168/LMCS-7(1:11)2011), §2.5, Definition 2.7 (not read; unverified).
