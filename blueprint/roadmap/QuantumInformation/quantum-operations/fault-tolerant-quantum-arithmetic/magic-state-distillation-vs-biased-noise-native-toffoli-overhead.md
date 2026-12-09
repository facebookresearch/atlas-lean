# Magic-state distillation versus biased-noise native Toffoli space-time overhead

In isotropic 2D surface codes, each logical Toffoli gate requires distilling $4$–$7$ $|T\rangle$ (or one $|\mathrm{CCZ}\rangle$) magic states with space-time volume $O(d^3 \log^\gamma(1/\varepsilon))$, whereas biased-noise repetition-cat qubits execute native bias-preserving Toffoli gates directly in $O(d_Z)$ cycles on $O(d_Z)$ modes.

Compare the physical space-time volume (physical qubits $\times$ code cycles) required to execute a single logical Toffoli ($\mathrm{CCX}$) gate to target logical infidelity $\varepsilon \in (0, 1/2)$ in two fault-tolerant architectures operating at physical error rate $p$ below threshold.

**(Theorem, Guillaud–Mirrahimi 2019, 2021; Chamberland et al. 2022; Gouzien–Sangouard 2021).**

**(1) Isotropic 2D surface-code magic-state factory volume.** Because a 2D surface code has no transversal non-Clifford gate, executing a logical Toffoli gate requires magic-state distillation of either $4$ $|T\rangle$ states (via Jones/Gidney measurement-assisted Toffoli) or $1$ $|\mathrm{CCZ}\rangle$ state. At code distance $d = \Theta(\log(1/\varepsilon))$ ($O(d^2)$ physical qubits per logical qubit, $O(d)$ cycles per logical lattice-surgery operation) and iterated distillation exponent $\gamma = \log_{d_{\mathrm{dist}}}(n_{\mathrm{dist}}/k_{\mathrm{dist}}) > 0$, the space-time volume per logical Toffoli scales as

$$
V_{\mathrm{Toff}}^{\mathrm{surf}}(\varepsilon) = O\!\left(d^3 \log^\gamma(1/\varepsilon)\right) = O\!\left(\log^{3 + \gamma}(1/\varepsilon)\right)
$$

(in optimized multi-level factories where early rounds use smaller code distances, the asymptotic volume approaches $O(d^3) = O(\log^3(1/\varepsilon))$ with a large constant overhead factor from routing and distillation footprints).

**(2) Biased-noise repetition-cat native Toffoli volume.** On distance-$d_Z$ ($d_Z = \Theta(\log(1/\varepsilon))$) repetition-cat qubits equipped with native physical bias-preserving Toffoli gates, provided the physical bit-flip error rate satisfies $p_X \le c\, \varepsilon / d_Z^2$ (for a sufficiently small constant $c > 0$), a fault-tolerant logical Toffoli gate is realized directly via bias-preserving $|\mathrm{CCX}\rangle$ verification/teleportation gadgets without $T$-state distillation factories, consuming $O(d_Z)$ physical bosonic modes over $O(d_Z)$ syndrome-extraction cycles—giving space-time volume

$$
V_{\mathrm{Toff}}^{\mathrm{rep\text{-}cat}}(\varepsilon) = O(d_Z^2) = O\!\left(\log^2(1/\varepsilon)\right)
$$

(saving at least a full factor $\Theta(\log(1/\varepsilon))$ in space-time volume per Toffoli gate relative to isotropic 2D surface codes).

## Proof sketch

In an isotropic 2D planar surface code of distance $d = \Theta(\log(1/\varepsilon))$, each logical patch occupies $\Theta(d^2)$ physical qubits and each fault-tolerant logical gate cycle takes $\Theta(d)$ measurement rounds, so one logical operation has volume $\Theta(d^3)$; multiplying by the $O(\log^\gamma(1/\varepsilon))$ raw states per distilled magic state yields $V_{\mathrm{Toff}}^{\mathrm{surf}}(\varepsilon) = O(d^3 \log^\gamma(1/\varepsilon))$. In contrast, a distance-$d_Z$ 1D repetition-cat logical qubit uses $2 d_Z - 1 = O(d_Z)$ physical modes, and a fault-tolerant logical Toffoli via bias-preserving physical Toffoli gates (Guillaud–Mirrahimi 2019, Section IV.C) completes in $O(d_Z)$ syndrome cycles on $O(d_Z)$ modes, yielding volume $O(d_Z^2)$ whenever $O(d_Z^2 p_X) \le \varepsilon / 2$.

## Depends on

- [Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$](exact-t-count-of-unitary-toffoli-over-clifford-plus-t.md)
- [Magic-state distillation](../../quantum-error-correction/fault-tolerant-gates/magic-state-distillation.md)
- [Iterated magic-state distillation overhead and polylogarithmic scaling exponent](../../quantum-error-correction/decoding-and-thresholds-for-surface-and-ldpc-codes/iterated-magic-state-distillation-overhead-and-scaling-exponent.md)
- [Parameters of the planar surface code](../../quantum-error-correction/topological-codes/planar-surface-code-parameters.md)

## Proof depends on

- [Iterated magic-state distillation overhead and polylogarithmic scaling exponent](../../quantum-error-correction/decoding-and-thresholds-for-surface-and-ldpc-codes/iterated-magic-state-distillation-overhead-and-scaling-exponent.md)
- [Magic-state distillation](../../quantum-error-correction/fault-tolerant-gates/magic-state-distillation.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section IV.C. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section V. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section V. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- É. Gouzien and N. Sangouard, *Factoring 2048-bit RSA Integers in 177 Days with 13 436 Qubits and a Multimode Memory*, Phys. Rev. Lett. 127 (2021), 140503. [https://doi.org/10.1103/PhysRevLett.127.140503](https://doi.org/10.1103/PhysRevLett.127.140503)
