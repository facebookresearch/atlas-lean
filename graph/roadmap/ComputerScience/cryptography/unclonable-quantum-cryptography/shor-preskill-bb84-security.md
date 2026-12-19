# Shor–Preskill theorem: unconditional information-theoretic security of BB84 quantum key distribution

Over an adversarially controlled quantum channel paired with an *authenticated* public classical channel, the Bennett–Brassard 1984 (BB84) prepare-and-measure quantum key distribution protocol is unconditionally secure against arbitrary coherent quantum eavesdropping attacks up to the Shor–Preskill error threshold $11\%$.

**Theorem (Shor and Preskill, 2000; Mayers, 2001).** Consider the BB84 prepare-and-measure quantum key distribution protocol (with ideal single-qubit state preparation and measurement) executed over an untrusted quantum channel controlled by an arbitrary coherent quantum eavesdropper Eve together with an *authenticated* public classical channel (which Eve may read but cannot modify). Fix in advance a tolerated bit-error threshold $\delta \in (0, 1/2)$ satisfying

$$
1 - 2 h_2(\delta) > 0 \qquad (\text{equivalently, } \delta < \delta_0 \approx 0.110028),
$$

where $h_2(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2(1 - \delta)$ is the binary entropy function, together with a family of CSS quantum error-correcting codes $(C_1, C_2)$ correcting typical bit-flip and phase-flip errors of density $\delta + \eta$ for some fixed $\eta > 0$ for error reconciliation and privacy amplification. In the protocol, Alice and Bob sacrifice a random sample of check qubits in matching random bases and **abort** if the observed error fraction exceeds $\delta$. Then for every asymptotic key rate $R < 1 - 2 h_2(\delta)$ (Shor and Preskill, 2000; unconditional security at a smaller threshold was proved earlier by Mayers (preprint 1996; *J. ACM* 2001)), except with exponentially small probability $\le 2^{-\Omega(n)}$ over the protocol's randomness, either the protocol aborts or Alice and Bob extract identical $R n$-bit secret keys $K$ whose Holevo quantity with Eve's arbitrary coherent quantum ancilla—and hence the mutual information of any measurement on Eve's system—is at most $2^{-\Omega(n)}$.

## Depends on

- [Distance of a CSS code](../../../QuantumInformation/quantum-error-correction/css-codes/distance-of-a-css-code.md)

## Proof depends on

- [Good CSS codes exist](../../../QuantumInformation/quantum-error-correction/bounds-on-quantum-codes/good-css-codes-exist.md)

## Expansion

Add a planned definition page for the full BB84 protocol with error reconciliation and privacy amplification, plus a planned proof-prerequisite page for the existence of CSS codes of rate approaching $1 - 2 h_2(\delta)$ that correct *typical* random bit-flip and phase-flip errors of density $\delta$ (whereas a worst-case minimum-distance Gilbert–Varshamov bound, as in [good CSS codes](../../../QuantumInformation/quantum-error-correction/bounds-on-quantum-codes/good-css-codes-exist.md), yields only rate $1 - 2 h_2(2\delta)$, which is positive only for $\delta \lesssim 5.5\%$ rather than $11\%$). Formalize the Shor–Preskill reduction chain: (1) begin with the Lo–Chau (1999) entanglement-purification QKD protocol using a CSS code $C_1 / C_2$ that corrects typical errors up to rate $\delta$ (using the random basis choice so one observed check-bit error rate bounds both bit-flip and phase-flip rates); (2) prove that fidelity $\ge 1 - 2^{-\Omega(n)}$ to $|\Phi^+\rangle^{\otimes R n}$ bounds Eve's Holevo quantity (and accessible mutual information) by $2^{-\Omega(n)}$; and (3) commute Alice's and Bob's $Z$-basis key measurements past CSS phase-error correction (which reduces to classical coset privacy amplification via $C_2$, requiring no quantum memory) to prove prepare-and-measure BB84 yields the identical classical–quantum joint state with Eve.

## Sources

- P. W. Shor and J. Preskill, "Simple proof of security of the BB84 quantum key distribution protocol", *Physical Review Letters* 85(2) (2000), 441–444.
- D. Mayers, "Unconditional security in quantum cryptography", *Journal of the ACM* 48(3) (2001), 351–406.
- H.-K. Lo and H. F. Chau, "Unconditional security of quantum key distribution over arbitrarily long distances", *Science* 283(5410) (1999), 2050–2056.
