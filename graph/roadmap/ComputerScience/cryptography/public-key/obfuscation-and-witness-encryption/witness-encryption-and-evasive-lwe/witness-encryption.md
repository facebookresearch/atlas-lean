# Witness encryption for NP languages

Let $L$ be an NP language with polynomial-time relation $R$. A *witness encryption* scheme for $L$ consists of polynomial-time algorithms $\mathsf{Enc}(1^\lambda,x,m)\to\mathsf{ct}$, for a message bit $m\in\{0,1\}$, and $\mathsf{Dec}(\mathsf{ct},w)$ such that (correctness) if $R(x,w)=1$ then $\mathsf{Dec}(\mathsf{Enc}(1^\lambda,x,m),w)=m$, and (soundness security) for every probabilistic polynomial-time adversary $A$ there is a negligible function $\nu$ such that for every $x\notin L$, $\bigl|\Pr[A(\mathsf{Enc}(1^\lambda,x,0))=1]-\Pr[A(\mathsf{Enc}(1^\lambda,x,1))=1]\bigr|<\nu(\lambda)$. The statement $x$ is fixed in this quantifier order, not chosen by the adversary. The statement $x$ acts as the public key and any witness as a decryption key. The scheme is **subexponentially secure** if for some constant $c>0$ distinguishers of size $2^{\lambda^{c}}$ have advantage at most $2^{-\lambda^{c}}$ for every $x\notin L$.

## Remarks

The source's claims beyond the statement above. Huang, Ilango and Ren (ECCC TR23-046, revision 1 (28 July 2025), Section 2.1: the paragraph before Theorem 2.4, Theorem 2.4 and Remark 2.5) start from the known fact [GGH+16] that iO (indistinguishability obfuscation) gives, as a special case, witness encryption whose Decrypt is deterministic. Applied to the Jain–Lin–Sahai iO [JLS21, JLS22b], it means that witness encryption secure against subexponential attackers exists provided three subexponential hypotheses hold, all regarded as well-founded; their Theorem 2.4 (informal, after [JLS22b, JLS22a]) states that conditional existence.

Remark 2.5 compares notions. In [JLS22b], subexponential security means that circuits whose size $S$ is an arbitrary polynomial achieve advantage no more than an $\epsilon$ that is subexponentially small; Huang, Ilango and Ren instead use the other standard notion, with $S$ and $\epsilon$ both subexponential. They stress that the [JLS22b] result holds for their notion too once each of the three hypotheses is made correspondingly stronger [JLS22a], and that those stronger versions remain plausible and well-founded.

## Depends on

- [Distinguishing advantage](../../../security-games/games-and-advantages/advantage.md)

## Sources

- Sanjam Garg, Craig Gentry, Amit Sahai, Brent Waters, "Witness Encryption and its Applications", STOC (2013), IACR ePrint 2013/258, Definition 3.1.
- Yizhi Huang, Rahul Ilango and Hanlin Ren, "NP-Hardness of Approximating Meta-Complexity: A Cryptographic Approach", STOC (2023), ECCC TR23-046.
