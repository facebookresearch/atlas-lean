# Implausibility of differing-inputs obfuscation with auxiliary input

Garg, Gentry, Halevi and Wichs showed that if a certain special-purpose obfuscator exists, then general differing-inputs obfuscation and extractable witness encryption with auxiliary input cannot exist.

**Theorem (Garg–Gentry–Halevi–Wichs, 2014).** Assume the existence of a specific special-purpose obfuscator for a family of signature-checking programs (one that is virtual black-box secure for this family with respect to auxiliary input, a seemingly weak assumption), together with secure signatures. Then: (a) there is no differing-inputs obfuscator for all polynomial-size circuits with respect to arbitrary auxiliary input, that is, no obfuscator such that any efficient adversary distinguishing $\mathcal{O}(C_0)$ from $\mathcal{O}(C_1)$ given auxiliary input $z$ can be turned into an extractor finding an input on which $C_0$ and $C_1$ differ; (b) there is no extractable witness encryption for NP with respect to arbitrary auxiliary input.

## Expansion

Consider two circuits that differ only on inputs that are valid signatures of a hidden message, and give the adversary as auxiliary input an obfuscation of a program that, given an obfuscated circuit, tests it on a signature of that message. The adversary distinguishes the two obfuscations by running the auxiliary program, while no extractor can find a differing input, which would be a forged signature, because the special-purpose obfuscation hides the signature.

Key unstated prerequisites needed before this node is ready for formalization:

- Differing-inputs (extractability) obfuscation and indistinguishability obfuscation.
- Extractable witness encryption.
- Existentially unforgeable signatures and obfuscation with auxiliary input.

## Depends on

- [Indistinguishability and virtual black-box obfuscation](indistinguishability-and-virtual-black-box.md)

## Proof depends on

- [Indistinguishability and virtual black-box obfuscation](indistinguishability-and-virtual-black-box.md)

## Sources

- S. Garg, C. Gentry, S. Halevi and D. Wichs, "On the Implausibility of Differing-Inputs Obfuscation and Extractable Witness Encryption with Auxiliary Input", Advances in Cryptology – CRYPTO 2014, LNCS 8616, 518–535, [https://doi.org/10.1007/978-3-662-44371-2_29](https://doi.org/10.1007/978-3-662-44371-2_29) (main implausibility theorems).
