# Joint weight in the decoding model

In the decoding model of a grammar $G$, a labelling
$\ell$ and label weights $\pi$, with the positions as observations, the joint weight of a state
path $z = (z_0, \dots, z_T)$ is $\prod_{i \le T} \pi_i(\ell(z_i))$ if $z$ is admissible and
$0$ otherwise.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
