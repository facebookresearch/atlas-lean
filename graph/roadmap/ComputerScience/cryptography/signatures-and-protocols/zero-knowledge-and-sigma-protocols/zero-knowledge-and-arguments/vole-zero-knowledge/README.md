# VOLE, IT-MACs and QuickSilver Zero Knowledge

A [VOLE correlation](vole-correlations.md) $q = v + u\,\Delta$ over a commutative ring gives the prover vectors $u, v$ and the verifier a global key $\Delta$ and a vector $q$. Over a finite ring the ideal functionality [samples it from uniform coins](../sample-eq-map-uniform.md) $u$, $v$ and $\Delta$, and both parties read the same draw. An information-theoretic MAC (IT-MAC) on a value $x$ is [checked by the opening relation](../is-authenticated-iff.md) $k = m + x\,\Delta$ between the prover's tag $m$ and the verifier's key $k$; each coordinate of a VOLE correlation is one, with value $u_i$, tag $v_i$ and key $q_i$. The prover commits to a witness $x$ by sending the correction $d = x - u$, after which the updated key [authenticates $x$ with the original tag](../is-authenticated-corrected-key.md), and authenticated values admit [local linear combinations](../is-authenticated-sum-smul.md).

- [VOLE correlations](vole-correlations.md)
- [Hiding of VOLE commitments and binding of IT-MAC openings](it-mac-hiding-and-binding.md)
- [Multiplication checks for IT-MACs over $\mathbb{Z}_{N^\zeta}$](ring-it-mac-multiplication-check.md)
- [Soundness of the VOLE multiplication check](vole-multiplication-check.md)
- [Zero knowledge of masked VOLE multiplication checks](masked-multiplication-check-zero-knowledge.md)
- [QuickSilver checks for polynomial constraints of arbitrary degree](quicksilver-higher-degree-check.md)
- [VOLE-based zero-knowledge proofs for arithmetic circuits](vole-circuit-zero-knowledge.md)
