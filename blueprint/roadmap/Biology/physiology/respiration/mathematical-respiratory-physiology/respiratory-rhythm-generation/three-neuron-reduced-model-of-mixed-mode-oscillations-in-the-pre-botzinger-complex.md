# Three-neuron reduced model of mixed-mode oscillations in the pre-Bötzinger complex

Three mutually excitatory, non-spiking activity-based neurons, $i \in \{1, 2, 3\}$, each standing for a cluster of
pre-Bötzinger neurons of similar excitability, have membrane potentials $V_i$ and persistent-sodium inactivation
variables $h_{NaPi}$ satisfying

$$C \frac{dV_i}{dt} = -I_{NaPi} - I_{Li} - I_{SynEi}, \qquad \tau_{hNaP}(V_i) \frac{dh_{NaPi}}{dt} = h_{NaP\infty}(V_i) - h_{NaPi},$$

with capacitance $C > 0$ and currents

$$I_{NaPi} = \bar g_{NaP}\, m_{NaP\infty}(V_i)\, h_{NaPi}\,(V_i - E_{Na}), \qquad I_{Li} = \bar g_L\,(V_i - E_{Li}), \qquad I_{SynEi} = \sum_{j \ne i} w_{ji}\, f(V_j)\, \bar g_{SynE}\,(V_i - E_{SynE}),$$

where the leak reversal potentials $E_{Li}$ differ between the neurons and set their excitabilities, the connection
weights are equal, $w_{ji} = w \ge 0$, and

$$f(V) = \begin{cases} 0, & V < V_{min}, \\ (V - V_{min})/(V_{max} - V_{min}), & V_{min} \le V < V_{max}, \\ 1, & V \ge V_{max}, \end{cases}$$

$$m_{NaP\infty}(V) = \bigl(1 + e^{(V - V_{mNaP})/k_{mNaP}}\bigr)^{-1}, \quad h_{NaP\infty}(V) = \bigl(1 + e^{(V - V_{hNaP})/k_{hNaP}}\bigr)^{-1}, \quad \tau_{hNaP}(V) = \frac{\tau_{hNaPmax}}{\cosh\bigl((V - V_{\tau hNaP})/k_{\tau hNaP}\bigr)},$$

with $C > 0$, $V_{min} < V_{max}$, positive conductances, $\tau_{hNaPmax} > 0$ and nonzero slope parameters $k_{mNaP}$,
$k_{hNaP}$, $k_{\tau hNaP}$ (these conditions, including the nonvanishing of the slopes, are page restrictions, needed for the displayed formulas to be defined; the source gives parameter values, not these conditions). Persistent-sodium activation is instantaneous;
fast spiking currents are omitted.

## Remarks

**The source's claims beyond the statement above.** "EL was uniformly distributed across the 3 neurons in the range [-54.5, -63.5] mV to produce one neuron that was intrinsically quiescent and two that were intrinsically oscillating at different frequencies (Figure 5B1)" (Materials and methods, "Reduced model formalization"); its Table 2 gives the synaptic connections as "$w_{ji}=w \in [0.0, 5.0]$".

## Depends on

## Proof depends on

## Sources

- B. J. Bacak, T. Kim, J. C. Smith, J. E. Rubin and I. A. Rybak, "Mixed-mode oscillations and population bursting in the pre-Bötzinger complex", *eLife* 5 (2016), e13403, <https://doi.org/10.7554/elife.13403>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC4846382/>), Materials and methods, "Reduced model formalization", Equations (10)–(18) (three activity-based neurons, persistent sodium, leak and excitatory synaptic currents, equal weights $w_{ji} = w$, the piecewise linear output, the gating functions and the inactivation equation) and Table 2 (parameter values, taken from earlier reduced respiratory models). The source writes the time constant as $\tau_{hNaP}$ in (16) and $\tau_{hNaP\infty}$ in (18); both name the same function.
