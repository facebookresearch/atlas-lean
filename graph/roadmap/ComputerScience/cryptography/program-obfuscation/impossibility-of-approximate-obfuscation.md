# Impossibility of approximate virtual black-box obfuscation

Bitansky and Paneth proved that, assuming trapdoor permutations, some function families cannot be virtual black-box obfuscated even approximately, with errors on a constant fraction of inputs.

**Theorem (Bitansky–Paneth, 2013).** Assume (enhanced) trapdoor permutations exist. There is a family of polynomial-size circuits $\{C_k\}$ with the following property: for every efficient obfuscator $\mathcal{O}$ such that $\mathcal{O}(C_k)$ agrees with $C_k$ on all but a small constant fraction of inputs (the fraction fixed in the source) with overwhelming probability, there is an efficient adversary $A$ that, given $\mathcal{O}(C_k)$, learns a predicate of $k$ with probability noticeably better than any efficient simulator with oracle access to $C_k$. In particular approximate virtual black-box obfuscation is impossible in general. As an application, every language in NP has a resettably sound zero-knowledge argument, assuming one-way functions.

## Expansion

The construction makes the function family robustly unobfuscatable by using a resettably sound zero-knowledge argument in which the circuit plays the verifier; any approximate implementation still behaves as a verifier on most inputs, and the adversary extracts the hidden key by running the argument's simulator with the obfuscated circuit, which non-black-box use permits but oracle access does not. Error-correction techniques tolerate the constant fraction of errors.

Key unstated prerequisites needed before this node is ready for formalization:

- Virtual black-box obfuscation and its impossibility for exact obfuscators.
- Resettable soundness and non-black-box simulation.
- Trapdoor permutations and zero-knowledge arguments.

## Depends on

- [Indistinguishability and virtual black-box obfuscation](indistinguishability-and-virtual-black-box.md)

## Proof depends on

- [Impossibility of virtual black-box obfuscation](impossibility-of-virtual-black-box-obfuscation.md)
- [Indistinguishability and virtual black-box obfuscation](indistinguishability-and-virtual-black-box.md)

## Sources

- N. Bitansky and O. Paneth, "On the impossibility of approximate obfuscation and applications to resettable cryptography", Proc. 45th ACM STOC (2013), 241–250, [https://doi.org/10.1145/2488608.2488639](https://doi.org/10.1145/2488608.2488639) (main impossibility theorem and its resettable-soundness application).
