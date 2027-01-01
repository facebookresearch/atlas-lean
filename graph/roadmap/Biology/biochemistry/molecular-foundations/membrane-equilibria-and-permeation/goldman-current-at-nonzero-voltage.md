# Goldman current at nonzero voltage

Consider one ion species in the [constant-field membrane ion-transport model](constant-field-membrane-transport-model.md). Let $a>0$ be the membrane thickness, $D>0$ the diffusion coefficient, and $\beta>0$ the common partition coefficient at the two interfaces. Set $P=D\beta/a$. Let $R>0$ be the gas constant, $T>0$ the absolute temperature, $F>0$ the Faraday constant, and $z\in\mathbb{Z}\setminus\{0\}$ the ion valence. Let $C_{\mathrm{in}},C_{\mathrm{out}}\ge 0$ be the inner and outer bulk concentrations. The concentration profile $c$ inside the membrane satisfies $c(0)=\beta C_{\mathrm{in}}$ and $c(a)=\beta C_{\mathrm{out}}$. For any nonzero membrane voltage $V$ (inner minus outer electric potential), the steady electric current density is

$$
I(V)=Pz^2\frac{F^2V}{RT}\frac{C_{\mathrm{in}}e^{zFV/(RT)}-C_{\mathrm{out}}}{e^{zFV/(RT)}-1}.
$$

Positive current denotes net transport of electric charge from the inside to the outside.

## Depends on

- [Constant-field membrane ion-transport model](constant-field-membrane-transport-model.md)

## Proof depends on

- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", Journal of General Physiology 149(10) (2017), 911–920, doi:10.1085/jgp.201711839, Introduction, Eq. (1), and Appendix A, Eqs. (A2)–(A11).
