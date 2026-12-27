# Locality of RGSep reductions under a local frame

Use the RGSep operational semantics over a fixed separation algebra $(M,\uplus,\emptyset)$ with local primitive commands. Fix a command $C$, a semantic rely relation $R$ on $M$, and heaps $l,f,s\in M$ such that $l\uplus f$ is defined and $(l\uplus f,s)$ is a structured state. Suppose a finite run under $R$ from $(C,(l\uplus f,s))$ reaches a configuration $K$. Then either a finite run under $R$ from $(C,(l,s))$ reaches $\mathrm{fault}$, or there exist a command $D$ and heaps $m,t\in M$ such that a finite run under $R$ from $(C,(l,s))$ reaches $(D,(m,t))$, the sum $m\uplus f$ is defined, and $K=(D,(m\uplus f,t))$. In particular, if $K=\mathrm{fault}$, only the first alternative is possible. A finite run may have zero steps and may include both program and environment steps.

## Depends on

- [Operational semantics of RGSep programs over structured states](operational-semantics-of-rgsep-programs.md)

## Proof depends on

None.

## Sources

- V. Vafeiadis, *Modular fine-grained concurrency verification*, PhD thesis, University of Cambridge, Technical Report UCAM-CL-TR-726, July 2008, https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-726.pdf, Section 3.3, Lemma 20, parts 1–2, p. 46.
