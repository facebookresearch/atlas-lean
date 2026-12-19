# Verifiable fully homomorphic encryption (vFHE)

A verifiable fully homomorphic encryption (vFHE) scheme augments FHE with an evaluation proof $\pi$ so that a client outsourcing computation $f(x)$ to an untrusted server can verify both confidentiality of $x$ and correctness of the returned ciphertext $\hat{c} = \mathsf{Eval}(f, c)$ in time much smaller than evaluating $f$.

A **verifiable fully homomorphic encryption (vFHE)** scheme for a circuit class $\mathcal{C}$ extends an FHE scheme $(\mathsf{KeyGen}, \mathsf{Enc}, \mathsf{Eval}, \mathsf{Dec})$ by replacing $\mathsf{Eval}$ with a prover-augmented evaluation algorithm $\mathsf{Eval}(\mathrm{evk}, C, c) \to (\hat{c}, \pi)$ and adding a verification algorithm $\mathsf{Verify}(\mathrm{vk}, C, c, \hat{c}, \pi) \to \{\mathsf{accept}, \mathsf{reject}\}$ (designated-verifier when $\mathrm{vk}$ depends on $\mathrm{sk}$, or publicly verifiable when $\mathrm{vk}$ is public).

A vFHE scheme must satisfy four properties:

1. **Correctness:** Honestly evaluated pairs $(\hat{c}, \pi) \leftarrow \mathsf{Eval}(\mathrm{evk}, C, \mathsf{Enc}(\mathrm{pk}, x))$ satisfy $\mathsf{Verify}(\mathrm{vk}, C, c, \hat{c}, \pi) = \mathsf{accept}$ and $\mathsf{Dec}(\mathrm{sk}, \hat{c}) = C(x)$.
2. **Confidentiality (IND-CPA / context hiding):** Fresh ciphertexts hide $x$ semantically even against adversaries that query the verification oracle (with care to avoid decryption-error leakage under CCA/vFHE attacks).
3. **Soundness:** No PPT adversary given $(\mathrm{pk}, \mathrm{evk}, c)$ can produce $(C, \hat{c}^*, \pi^*)$ such that $\mathsf{Verify}(\mathrm{vk}, C, c, \hat{c}^*, \pi^*) = \mathsf{accept}$ yet $\mathsf{Dec}(\mathrm{sk}, \hat{c}^*) \neq C(x)$ (or $\hat{c}^*$ is not a valid homomorphic evaluation of $C$ on $c$), except with negligible probability in $\lambda$.
4. **Succinct verification:** Running $\mathsf{Verify}$ takes time strictly sublinear in $|C|$ (typically $O(\operatorname{poly}(\lambda, \log |C|))$ after preprocessing $C$).

Instantiations combine FHE with homomorphic MACs/authenticators (designated-verifier) or succinct zero-knowledge arguments / SNARKs proving correct execution of the FHE evaluation circuit (publicly verifiable).

## Depends on

- [Bootstrapping gives leveled fully homomorphic encryption](../../public-key/homomorphic-encryption/bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Proof depends on

None.

## Sources

- R. Gennaro, C. Gentry, and B. Parno, "Non-interactive verifiable computing: outsourcing computation to untrusted workers", in *CRYPTO 2010*, Lecture Notes in Computer Science 6223, Springer, 2010, pp. 465–482, [doi:10.1007/978-3-642-14623-7_25](https://doi.org/10.1007/978-3-642-14623-7_25), Section 2.
- D. Fiore, R. Gennaro, and V. Pastro, "Efficiently verifiable computation on encrypted data", in *ACM CCS 2014*, ACM, 2014, pp. 844–855, [doi:10.1145/2660267.2660366](https://doi.org/10.1145/2660267.2660366).
