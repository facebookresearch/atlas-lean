# Monotonicity of the RGSep guarantee predicate

Use the RGSep operational semantics over a fixed separation algebra $(M,\uplus,\emptyset)$ with local primitive commands. Let $C$ be a command, let $(l,s)$ be a structured state, and let $f\in M$ be such that $l\uplus f$ is defined and $(l\uplus f,s)$ is also a structured state. Let $R,R'$ be semantic rely relations and $G,G'$ semantic guarantee relations on $M$, with $R'\subseteq R$ and $G\subseteq G'$. If $(C,(l,s),R)$ guarantees $G$, then $(C,(l\uplus f,s),R')$ guarantees $G'$. Thus extending only the local heap, restricting environment interference, and enlarging the allowed program effects preserve the guarantee predicate, separately or together.

## Depends on

- [Operational semantics of RGSep programs over structured states](operational-semantics-of-rgsep-programs.md)
- [Semantic validity of RGSep judgments](semantic-validity-of-rgsep-judgments.md)

## Proof depends on

- [Locality of RGSep reductions under a local frame](locality-of-rgsep-reductions.md)
- [Monotonicity of RGSep reductions in the rely](rgsep-reductions-rely-monotonicity.md)

## Sources

- V. Vafeiadis, *Modular fine-grained concurrency verification*, PhD thesis, University of Cambridge, Technical Report UCAM-CL-TR-726, July 2008, https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-726.pdf, Section 3.3, Lemma 21, p. 46.
