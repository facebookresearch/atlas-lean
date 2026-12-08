# Non-adiabatic gate error scaling and optimal gate duration for dissipative cat gates

For a dissipative cat gate of duration $T > 0$ at fixed amplitude $|\alpha|$, non-adiabatic leakage $p_Z^{\mathrm{na}} \propto 1/(\kappa_2 T)$ competes with photon-loss dephasing $p_Z^{\mathrm{loss}} \propto |\alpha|^2 \kappa_1 T$, yielding $p_Z^*(Z(\theta)) = \frac{|\theta|}{2|\alpha|}\sqrt{\kappa_1/\kappa_2}$ and $p_Z^*(\mathrm{CNOT}) = \Theta(\sqrt{\kappa_1/\kappa_2})$.

Consider bias-preserving dissipative cat gates of duration $T > 0$ at real amplitude $\alpha \ge 1$ under two-photon stabilization rate $\kappa_2 > 0$ and single-photon loss rate $\kappa_1 > 0$ satisfying $\kappa_1 \ll \kappa_2$ in the adiabatic/Zeno regime $\kappa_2 \alpha^2 T \gg 1$.

**(Theorem, Guillaud–Mirrahimi 2019, Section III; Guillaud–Mirrahimi 2021, Section III; Chamberland et al. 2022, Appendix B).**

**(1) Zeno $Z(\theta)$ rotation scaling ($|\alpha|^{-4}$ non-adiabatic error).** Under the constant resonant drive $H_Z = \varepsilon_Z(a + a^\dagger)$ with $\varepsilon_Z = \theta / (4 \alpha T)$ ($\theta \neq 0$), second-order adiabatic elimination of the displaced excited state $D(\pm\alpha)|1\rangle$ (which decays at rate $\Gamma_1 = 4 \kappa_2 \alpha^2$) yields the effective non-adiabatic phase-flip jump rate $\gamma_Z^{\mathrm{na}} = \varepsilon_Z^2 / (\kappa_2 \alpha^2) = \theta^2 / (16 \alpha^4 \kappa_2 T^2)$. Integrating over $[0, T]$ and adding single-photon loss $p_Z^{\mathrm{loss}}(T) = \kappa_1 \alpha^2 T$ gives

$$
p_Z^{(Z(\theta))}(T) = \kappa_1 \alpha^2 T + \frac{\theta^2}{16 \alpha^4 \kappa_2 T},
$$

minimized over $T > 0$ at

$$
T_{\mathrm{opt}}^{(Z(\theta))} = \frac{|\theta|}{4 \alpha^3 \sqrt{\kappa_1 \kappa_2}}, \qquad p_Z^{(Z(\theta))}\bigl(T_{\mathrm{opt}}\bigr) = \frac{|\theta|}{2 \alpha}\sqrt{\frac{\kappa_1}{\kappa_2}}.
$$

**(2) Topological $\mathrm{CNOT}$ scaling ($|\alpha|^{-2}$ non-adiabatic error).** For the two-mode topological $\mathrm{CNOT}$ gate with linear schedule $\dot{\theta} = \pi / T$ and feedforward $H_{\mathrm{CX}}(t) = \frac{\pi}{4\alpha T}(a_1 + a_1^\dagger - 2\alpha)(a_2^\dagger a_2 - \alpha^2)$, the control-mode non-adiabatic $Z$-error scales as $p_Z^{\mathrm{na}}(\mathrm{CNOT}, T) = \frac{C_{\mathrm{CX}}}{\alpha^2 \kappa_2 T}$ for an order-one schedule-dependent constant $C_{\mathrm{CX}} > 0$ (e.g., $C_{\mathrm{CX}} = \pi^2 / 16$ in the large-$\alpha$ linear-schedule adiabatic-elimination approximation; Guillaud–Mirrahimi 2019, Section III.B; Chamberland et al. 2022, Appendix B), while single-photon loss across both modes contributes $p_Z^{\mathrm{loss}}(\mathrm{CNOT}, T) = C_{\mathrm{loss}} \alpha^2 \kappa_1 T$ ($C_{\mathrm{loss}} > 0$). Minimizing $C_{\mathrm{loss}} \alpha^2 \kappa_1 T + C_{\mathrm{CX}} / (\alpha^2 \kappa_2 T)$ over $T > 0$ yields

$$
T_{\mathrm{opt}}^{(\mathrm{CNOT})} = \frac{1}{\alpha^2}\sqrt{\frac{C_{\mathrm{CX}}}{C_{\mathrm{loss}}\, \kappa_1 \kappa_2}}, \qquad p_Z^{(\mathrm{CNOT})}\bigl(T_{\mathrm{opt}}\bigr) = 2\sqrt{C_{\mathrm{loss}} C_{\mathrm{CX}}}\,\sqrt{\frac{\kappa_1}{\kappa_2}},
$$

which is independent of $\alpha$ at leading order and scales as $\Theta(\sqrt{\kappa_1 / \kappa_2})$.

## Proof sketch

For $Z(\theta)$, shifting to the displaced frame around $|\pm\alpha\rangle$ gives $D(\pm\alpha)^\dagger H_Z D(\pm\alpha) = \pm 2\alpha\varepsilon_Z + \varepsilon_Z(a + a^\dagger)$ and $D(\pm\alpha)^\dagger \sqrt{\kappa_2}(a^2 - \alpha^2) D(\pm\alpha) = \pm 2\sqrt{\kappa_2}\alpha a + \sqrt{\kappa_2} a^2$. On the truncated two-level space $\{|0\rangle, |1\rangle\}$ in each displaced well, $V_+ = \varepsilon_Z |1\rangle\langle 0|$, $L_g = \pm 2\sqrt{\kappa_2}\alpha |0\rangle\langle 1|$, and $H_{\mathrm{nh}} = -\frac{i}{2} L_g^\dagger L_g = -2 i \kappa_2 \alpha^2 |1\rangle\langle 1|$. Reiter–Sørensen adiabatic elimination gives the effective jump operator $L_{\mathrm{eff}} = -L_g H_{\mathrm{nh}}^{-1} V_+ = \mp \frac{i \varepsilon_Z}{\sqrt{\kappa_2}\alpha} |0\rangle\langle 0|$, i.e., $L_{\mathrm{eff}} = -\frac{i \varepsilon_Z}{\sqrt{\kappa_2}\alpha} \bar{Z}$ on $\mathcal{C}_\alpha$, with exact rate $|L_{\mathrm{eff}}|^2 = \varepsilon_Z^2 / (\kappa_2 \alpha^2) = \theta^2 / (16 \alpha^4 \kappa_2 T^2)$. For $\mathrm{CNOT}$, shifting both modes by $D(\pm\alpha)_1 \otimes D(\pm e^{i\theta}\alpha)_2$ leaves a residual $O(\dot{\theta}) = O(\pi/T)$ excitation coupling out of $\mathcal{C}_\alpha(t)$ against the $O(\kappa_2 \alpha^2)$ two-photon damping rate, yielding $p_Z^{\mathrm{na}} = C_{\mathrm{CX}} / (\alpha^2 \kappa_2 T)$. In both cases, AM–GM on $A T + B / T$ ($A, B > 0$) gives $T_{\mathrm{opt}} = \sqrt{B/A}$ and minimum value $2\sqrt{AB}$.

## Depends on

- [Zeno and adiabatic $Z(\theta)$ rotation on stabilized cat qubits](zeno-and-adiabatic-z-rotation-on-cat-qubits.md)
- [Topological bias-preserving CNOT gate on cat qubits and continuous-variable bypass](topological-bias-preserving-cnot-on-cat-qubits.md)
- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)

## Proof depends on

- [Second-order adiabatic elimination for open quantum systems](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/adiabatic-elimination-for-open-quantum-systems.md)
- [Single-photon loss action and linear phase-flip rate on cat qubits](../driven-dissipative-and-kerr-cat-qubits/single-photon-loss-action-and-linear-phase-flip-rate.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section III. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section III and Appendix B. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
