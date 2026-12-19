# Privacy-preserving decision tree and random forest evaluation

A privacy-preserving decision tree (or random forest) evaluation protocol evaluates a server-held decision tree $T$ of depth $d$ on a client-held feature vector $x \in \mathbb{R}^p$ so the client learns only $T(x)$ while the server learns nothing about $x$ and the client learns nothing about the split thresholds or feature indices of $T$.

Let $T$ be a binary decision tree of depth $d$ with internal decision nodes $v \in V_{\mathrm{int}}$ each carrying a feature index $j_v \in \{1, \dots, p\}$ and threshold $\theta_v \in \mathbb{R}$, and leaf nodes $\ell \in V_{\mathrm{leaf}}$ carrying class labels or scores $y_\ell$. A random forest $F = (T_1, \dots, T_M)$ outputs the majority vote or average $\frac{1}{M} \sum_{m=1}^M T_m(x)$.

A **privacy-preserving decision tree evaluation protocol** between a client holding $x \in \mathbb{R}^p$ and a server holding $T$ computes $T(x)$ under two-party semi-honest (or malicious) simulation security without disclosing $x$ to the server or $(j_v, \theta_v, y_\ell)$ (beyond public structural bounds such as depth $d$ or node count $|V|$) to the client.

Two standard cryptographic realizations are:
1. **Homomorphic polynomial/comparison evaluation (Bost–Popa–Tu–Goldwasser; Tai–Ma–Zhao–Chow):** Using additively or leveled homomorphic encryption, each internal comparison bit $b_v = \mathbf{1}[x_{j_v} < \theta_v]$ is computed encrypted (via integer comparison circuits or interactive millionaire subprotocols), and each root-to-leaf path cost $c_\ell = \sum_{v \in \mathrm{path}(\ell)} (b_v \oplus d_{v, \ell})$ vanishes if and only if $x$ routes to leaf $\ell$, so returning randomized pairs $(r_\ell c_\ell,\, y_\ell + r'_\ell c_\ell)$ reveals only $y_{\ell^*}$ to the client.
2. **Garbled-circuit / oblivious-transfer protocols:** Expressing feature selection via oblivious transfer and comparisons via Yao garbled circuits evaluates $T(x)$ in constant rounds with communication $O(|V| \cdot \lambda)$ (or $O(d \cdot \lambda)$ using oblivious RAM / path-ORAM selection).

## Depends on

- [Secure two-party inference with a public architecture](../../privacy-preserving-machine-learning/inference-security-models/secure-inference-functionality.md)
- [Garbling schemes and Yao's construction](../../signatures-and-protocols/secure-multiparty-computation/garbled-circuits-and-the-correctness-of-yao-s.md)

## Proof depends on

None.

## Sources

- R. Bost, R. A. Popa, S. Tu, and S. Goldwasser, "Machine learning classification over encrypted data", in *NDSS 2015*, Internet Society, 2015, [doi:10.14722/ndss.2015.23241](https://doi.org/10.14722/ndss.2015.23241), Section V.
- D. J. Wu, T. Feng, M. Naehrig, and K. Lauter, "Privately evaluating decision trees and random forests", *Proceedings on Privacy Enhancing Technologies (PoPETs)* **2016** (2016), 335–355, [doi:10.1515/popets-2016-0043](https://doi.org/10.1515/popets-2016-0043).
