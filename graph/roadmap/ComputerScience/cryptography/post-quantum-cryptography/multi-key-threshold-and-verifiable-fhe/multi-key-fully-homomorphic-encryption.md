# Multi-key fully homomorphic encryption (MKFHE)

A multi-key fully homomorphic encryption (MKFHE) scheme enables homomorphic evaluation of arbitrary circuits on ciphertexts encrypted independently under $N$ distinct public keys $(\mathrm{pk}_1, \dots, \mathrm{pk}_N)$ without prior joint key generation, producing an evaluated ciphertext decryptable jointly by all $N$ secret keys.

A (leveled or pure) **multi-key fully homomorphic encryption (MKFHE)** scheme for a class of circuits $\mathcal{C}$ and bound $N$ on the number of parties consists of five PPT algorithms $(\mathsf{Setup}, \mathsf{KeyGen}, \mathsf{Enc}, \mathsf{Eval}, \mathsf{Dec})$:

1. $\mathsf{Setup}(1^\lambda, 1^L) \to \mathrm{pp}$: generates public parameters (or common reference string) for security parameter $\lambda$ and multiplicative depth bound $L$.
2. $\mathsf{KeyGen}(\mathrm{pp}) \to (\mathrm{pk}_i, \mathrm{sk}_i)$: independently generates a key pair for party $i$ with no interaction with other parties.
3. $\mathsf{Enc}(\mathrm{pk}_i, m) \to c$: encrypts plaintext $m$ under party $i$'s public key.
4. $\mathsf{Eval}(C, (c_1, \mathrm{pk}_{i_1}), \dots, (c_k, \mathrm{pk}_{i_k})) \to \hat{c}$: given a circuit $C \in \mathcal{C}$ and ciphertexts encrypted under a subset of $K \le N$ distinct public keys $\{\mathrm{pk}_1, \dots, \mathrm{pk}_K\}$, outputs an evaluated ciphertext $\hat{c}$ associated with the key set $(\mathrm{pk}_1, \dots, \mathrm{pk}_K)$.
5. $\mathsf{Dec}((\mathrm{sk}_1, \dots, \mathrm{sk}_K), \hat{c}) \to y$: jointly decrypts $\hat{c}$ using the $K$ secret keys (often realized via a one-round distributed decryption protocol $\mathsf{PartDec} / \mathsf{FinDec}$).

An MKFHE scheme must satisfy:
- **Correctness:** $\mathsf{Dec}((\mathrm{sk}_1, \dots, \mathrm{sk}_K), \hat{c}) = C(m_1, \dots, m_k)$ with overwhelming probability;
- **Compactness:** $|\hat{c}| \le \operatorname{poly}(\lambda, L, K)$ independent of the circuit size $|C|$;
- **Semantic security:** IND-CPA security holds for every party's fresh ciphertexts even given all other parties' secret keys.

## Depends on

- [Bootstrapping gives leveled fully homomorphic encryption](../../public-key/homomorphic-encryption/bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Proof depends on

None.

## Sources

- A. López-Alt, E. Tromer, and V. Vaikuntanathan, "On-the-fly multiparty computation on the cloud via multikey fully homomorphic encryption", in *STOC 2012*, ACM, 2012, pp. 1219–1234, [doi:10.1145/2213977.2214086](https://doi.org/10.1145/2213977.2214086), Definition 3.1.
- A. Aloufi, P. Hu, Y. Song, and K. Lauter, "Computing blindfolded on data homomorphically encrypted under multiple keys: a survey", *ACM Computing Surveys* **54** (2021), Article 190, [doi:10.1145/3477139](https://doi.org/10.1145/3477139), Section 3.
