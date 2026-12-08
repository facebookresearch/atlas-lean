# Witness encryption for NP languages

Let $L$ be an NP language with polynomial-time relation $R$. A *witness encryption* scheme for $L$ consists of polynomial-time algorithms $\mathsf{Enc}(1^\lambda,x,m)\to\mathsf{ct}$, for a message bit $m\in\{0,1\}$, and $\mathsf{Dec}(\mathsf{ct},w)$ such that (correctness) if $R(x,w)=1$ then $\mathsf{Dec}(\mathsf{Enc}(1^\lambda,x,m),w)=m$, and (soundness security) for every probabilistic polynomial-time adversary $A$ there is a negligible function $\nu$ such that for every $x\notin L$, $\bigl|\Pr[A(\mathsf{Enc}(1^\lambda,x,0))=1]-\Pr[A(\mathsf{Enc}(1^\lambda,x,1))=1]\bigr|<\nu(\lambda)$. The statement $x$ is fixed in this quantifier order, not chosen by the adversary. The statement $x$ acts as the public key and any witness as a decryption key. The scheme is **subexponentially secure** if for some constant $c>0$ distinguishers of size $2^{\lambda^{c}}$ have advantage at most $2^{-\lambda^{c}}$ for every $x\notin L$.

## Remarks

The source's claims beyond the statement above.

> It is known that indistinguishability obfuscation iO implies witness encryption (with a deterministic Decrypt algorithm) as a special case [GGH+16]. Thus, by Jain, Lin, and Sahai’s breakthrough construction of iO [JLS21, JLS22b], subexponentially secure witness encryption exists conditioned on three well-founded assumptions.
>
> Theorem 2.4 (Informal version of [JLS22b, JLS22a]). Assuming three “well-founded” subexponential security assumptions, subexponentially secure witness encryption exists.
>
> Remark 2.5. We note that Jain-Lin-Sahai [JLS22b] uses a slightly different notion of subexponentially security than us. Their notion of subexponentially secure says $S$-sized circuits can get advantage at most $\epsilon$ where $S$ is any polynomial and $\epsilon$ is subexponentially small. In contrast, for our results, we use the (also standard) definition of subexponential security where $S$ and $\epsilon$ are both subexponential. We stress that the Jain-Lin-Sahai [JLS22b] result extends to our notion of subexponential security when one correspondingly strengthens the three assumptions [JLS22a] and that these strengthened assumptions are still reasonable and well-founded.

— Huang, Ilango and Ren, ECCC TR23-046, revision 1 (28 July 2025), Section 2.1: the paragraph before Theorem 2.4, Theorem 2.4 and Remark 2.5.

## Expansion

Statement prerequisites:

- [Indistinguishability of encryptions with error $\varepsilon$](../../../security-games-and-reductions/semantic-security-and-indistinguishability/ind-secure.md)

## Sources

- Sanjam Garg, Craig Gentry, Amit Sahai, Brent Waters, "Witness Encryption and its Applications", STOC (2013), IACR ePrint 2013/258, Definition 3.1.
- Yizhi Huang, Rahul Ilango and Hanlin Ren, "NP-Hardness of Approximating Meta-Complexity: A Cryptographic Approach", STOC (2023), ECCC TR23-046.
