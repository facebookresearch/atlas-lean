# Fold-change detection

Consider a dynamical system driven by a positive input signal $u(t)$, with internal state $x(t)$ and output $y(t)$, which starts at a steady state with output $y(0) = y_0$. The system shows *fold-change detection* (FCD) if, for every positive input $u_1(t)$ and every constant $p > 0$, the input $u_2(t) = p\,u_1(t)$ produces exactly the same output trajectory $y(t)$ as $u_1(t)$, the system being at steady state at time $0$ in each case.

So an FCD system responds only to relative changes of its input: two input steps with the same fold change but different absolute levels give the same response, with the same amplitude and timing. FCD implies exact adaptation, since the steady-state output is the same for the constant inputs $u$ and $pu$. Exact adaptation alone does not imply FCD (linear integral feedback is an example in the source).

## Depends on

None.

## Proof depends on

None.

## Sources

- Oren Shoval, Lea Goentoro, Yuval Hart, Avi Mayo, Eduardo Sontag and Uri Alon, "Fold-change detection and scalar symmetry of sensory input fields", *Proceedings of the National Academy of Sciences* 107(36) (2010), 15995–16000, <https://doi.org/10.1073/pnas.1002352107>. Read in the open-access text of the published article (PMC): sections "Definition of FCD" and "FCD Entails Exact Adaptation and Weber's Law but Is Not Guaranteed by Having Both".
