# Four-population reduced model of the respiratory central pattern generator

Four neural populations, each represented by one activity-based neuron with average membrane potential $V_i$, form a
reduced model of the brainstem respiratory network: an excitatory pre-inspiratory population of the pre-Bötzinger
complex ($i = 1$), an inhibitory early-inspiratory population of the pre-Bötzinger complex ($i = 2$), and inhibitory
post-inspiratory ($i = 3$) and augmenting-expiratory ($i = 4$) populations of the Bötzinger complex. With capacitance
$C > 0$,

$$C \frac{dV_1}{dt} = -I_{NaP} - I_K - I_{L_1} - I_{SynE_1} - I_{SynI_1}, \qquad C \frac{dV_i}{dt} = -I_{AD_i} - I_{L_i} - I_{SynE_i} - I_{SynI_i} \quad (i \in \{2, 3, 4\}),$$

where

$$I_{NaP} = \bar g_{NaP}\, m_{NaP}(V_1)\, h_{NaP}\,(V_1 - E_{Na}), \qquad I_K = \bar g_K\, m_K^4(V_1)\,(V_1 - E_K), \qquad I_{AD_i} = \bar g_{AD}\, m_{AD_i}\,(V_i - E_K), \qquad I_{L_i} = \bar g_L\,(V_i - E_L),$$

$$I_{SynE_i} = \bar g_{SynE}\,(V_i - E_{SynE}) \sum_{k=1}^{3} c_{ki}\, d_k \quad (i \ne 2), \qquad I_{SynE_2} = \bar g_{SynE}\,(V_2 - E_{SynE})\Bigl[a_{12} f_1(V_1) + \sum_{k=1}^{3} c_{k2}\, d_k\Bigr],$$

$$I_{SynI_i} = \bar g_{SynI}\,(V_i - E_{SynI}) \sum_{j \in \{2, 3, 4\},\ j \ne i} b_{ji}\, f_j(V_j),$$

with sigmoidal population outputs $f_i(V) = 1/\{1 + \exp[-(V - V_{1/2})/k_{V_i}]\}$, $k_{V_i} > 0$. The slow variables
satisfy

$$\tau_{hNaP}(V_1) \frac{dh_{NaP}}{dt} = h_{\infty NaP}(V_1) - h_{NaP}, \qquad \tau_{AD_i} \frac{dm_{AD_i}}{dt} = k_{AD_i} f_i(V_i) - m_{AD_i} \quad (i \in \{2, 3, 4\}),$$

with $V$ in mV and

$$m_{NaP}(V) = \frac{1}{1 + e^{-(V + 40)/6}}, \quad h_{\infty NaP}(V) = \frac{1}{1 + e^{(V + 48)/6}}, \quad \tau_{hNaP}(V) = \frac{\tau_{hNaPmax}}{\cosh[(V + 48)/12]}, \quad m_K(V) = \frac{1}{1 + e^{-(V + 29)/4}}.$$

The conductances, $C$, $\tau_{hNaPmax}$, $\tau_{AD_i}$ and $k_{AD_i}$ are positive; the weights $a_{12}$, $b_{ji}$, $c_{ki}$ and
the drives $d_1$, $d_2$, $d_3$ (from the pons, the retrotrapezoid nucleus and the raphé) are nonnegative. In the source,
transections are represented by setting drives to zero.

## Depends on

## Proof depends on

## Sources

- J. E. Rubin, N. A. Shevtsova, G. B. Ermentrout, J. C. Smith and I. A. Rybak, "Multiple Rhythmic States in a Model of the Respiratory Central Pattern Generator", *Journal of Neurophysiology* 101(4) (2009), 2146–2165, <https://doi.org/10.1152/jn.90958.2008>; PubMed Central author manuscript, read as the PMC article page (equations as images) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2695631/>, Methods, "Model description", Equations (1)–(6) (voltage equations, currents including the excitatory input from neuron 1 to neuron 2, inhibitory synaptic currents, sigmoidal outputs, slow inactivation and adaptation, gating functions), and "Model parameters" (default values; drives and transections). Equations were read from the page images M1–M16. The model is a reduction of the larger network model of Smith and coauthors; the bifurcation analysis of the rhythmic states is the paper's analysis and is numerical, not stated here.
