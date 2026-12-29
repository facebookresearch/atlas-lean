# Monotonicity of RGSep reductions in the rely

Use the RGSep operational semantics over a fixed separation algebra $(M,\uplus,\emptyset)$ with local primitive commands. Let $R$ and $R'$ be semantic rely relations on $M$ with $R\subseteq R'$. For any commands $C,D$ and structured states $\sigma,\tau$, if $(D,\tau)$ is reachable from $(C,\sigma)$ by a finite run under $R$, then it is reachable from $(C,\sigma)$ by a finite run under $R'$. Here a finite run may have zero steps and may include both program and environment steps.

## Depends on

- [Operational semantics of RGSep programs over structured states](operational-semantics-of-rgsep-programs.md)

## Proof depends on

None.

## Sources

- V. Vafeiadis, *Modular fine-grained concurrency verification*, PhD thesis, University of Cambridge, Technical Report UCAM-CL-TR-726, July 2008, https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-726.pdf, Section 3.3, Lemma 20, part 3, p. 46.
