# Binary and sign secrets give equivalent LWE problems for odd moduli

For odd `$q$`, the maps `$(A,b)\mapsto(A/2,\,b-(A/2)u)$` and `$(A,b)\mapsto(2A,\,b+Au)$` with `$u=(1,\dots,1)$` turn binary-secret LWE samples into `$\pm1$`-secret samples and back, and uniform samples into uniform samples, preserving the error and the number of samples.

Let `$q\ge3$` be an odd integer, `$n,m\ge1$`, `$\chi$` any error distribution on `$\mathbb{Z}_q$`, and `$u=(1,\dots,1)\in\mathbb{Z}_q^n$`. Let `$\mathrm{LWE}_{0,1}$` and `$\mathrm{LWE}_{\pm}$` denote LWE with `$m$` samples, modulus `$q$`, error `$\chi^m$` and secret uniform on `$\{0,1\}^n$`, respectively `$\{-1,1\}^n$` (taken modulo `$q$`).

1. The map `$\varphi(A,b)=(A/2,\;b-(A/2)u)$`, with `$A/2=2^{-1}A$` computed modulo `$q$`, sends `$\mathrm{LWE}_{0,1}$` to `$\mathrm{LWE}_{\pm}$` and the uniform distribution on `$\mathbb{Z}_q^{m\times n}\times\mathbb{Z}_q^m$` to itself; the new secret is `$2s-u$`.
2. The map `$\psi(A,b)=(2A,\;b+Au)$` sends `$\mathrm{LWE}_{\pm}$` to `$\mathrm{LWE}_{0,1}$` and uniform to uniform; the new secret is `$(s+u)/2$`.

In each direction, the joint law of the transformed public samples and transformed residue secret equals the target LWE joint law. For every `$A\in\mathbb{Z}_q^{m\times n}$`, `$s\in\mathbb{Z}_q^n$`, and `$e\in\mathbb{Z}_q^m$`, the exact identities are `$\varphi(A,As+e)=(A/2,(A/2)(2s-u)+e)$` and `$\psi(A,As+e)=(2A,(2A)((s+u)/2)+e)$`, retaining the same error vector `$e$`.

Consequently a distinguisher for one problem composed with the corresponding map is a distinguisher for the other with exactly the same advantage. The reductions are polynomial time and preserve the modulus, the dimension, the number of samples and the error distribution.

Here distinguishers take independent uniform coins in any finite nonempty coin set. Polynomial time means that one pair of algorithms computes the two sample maps uniformly over all allowed `$q,n,m$`, with time polynomial in total encoded input length. Inputs and outputs are `$(q,n,m,A,b)$`; residues use their least nonnegative representatives, matrices use lists of rows, and vectors use lists, with binary natural-number encoding and the existing self-delimiting product and list encodings. No primality hypothesis is required.

## Expansion

Statement prerequisites:

- [LWE with a prescribed secret distribution](lwe-with-a-secret-distribution.md)
- [Distinguishing advantage](../../../security-games/games-and-advantages/advantage.md)

## Sources

- Daniele Micciancio, "On the Hardness of Learning With Errors with Binary Secrets", Theory of Computing 14(13):1–17, 2018, https://doi.org/10.4086/toc.2018.v014a013, Lemmas 2.12 and 2.13 and the remark preceding them.
