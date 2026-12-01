# Reduced respiratory network model with a late-expiratory oscillator

Five neural populations, each represented by a single activity-based neuron with average membrane potential $V_i$, form
a reduced model of the brainstem respiratory network: the excitatory pre-inspiratory/inspiratory population of the
pre-Bötzinger complex ($i = 1$), the inhibitory early-inspiratory population of the pre-Bötzinger complex ($i = 2$), the
inhibitory post-inspiratory ($i = 3$) and augmenting-expiratory ($i = 4$) populations of the Bötzinger complex, and an
excitatory late-expiratory population of the retrotrapezoid nucleus/parafacial respiratory group ($i = 5$). With
capacitance $C > 0$,

$$C \dot V_i = -I_{NaPi} - I_{Ki} - I_{Li} - I_{SynEi} - I_{SynIi} \quad (i \in \{1, 5\}), \qquad C \dot V_i = -I_{ADi} - I_{Li} - I_{SynEi} - I_{SynIi} \quad (i \in \{2, 3, 4\}),$$

where

$$I_{NaPi} = \bar g_{NaP}\, m_{NaP}(V_i)\, h_{NaPi}\,(V_i - E_{Na}), \qquad I_{Ki} = \bar g_K\, m_K^4(V_i)\,(V_i - E_K) \qquad (i \in \{1, 5\}),$$

$$I_{ADi} = \bar g_{AD}\, m_{ADi}\,(V_i - E_K) \quad (i \in \{2, 3, 4\}), \qquad I_{Li} = \bar g_L\,(V_i - E_{Li}) \quad (i \in \{1, \dots, 5\}),$$

the excitatory synaptic currents are

$$I_{SynE1} = \bar g_{SynE}(V_1 - E_{SynE})\bigl(a_{51} f(V_5) + c_{11} d_1 + c_{21} d_2\bigr), \qquad I_{SynE2} = \bar g_{SynE}(V_2 - E_{SynE})\bigl(a_{12} f(V_1) + c_{12} d_1 + c_{22} d_2\bigr),$$

$$I_{SynEi} = \bar g_{SynE}(V_i - E_{SynE})\bigl(c_{1i} d_1 + c_{2i} d_2\bigr) \quad (i \in \{3, 4\}), \qquad I_{SynE5} = \bar g_{SynE}(V_5 - E_{SynE})\, c_{35}\, d_3 ,$$

and the inhibitory synaptic currents are

$$I_{SynIi} = \bar g_{SynI}(V_i - E_{SynI}) \sum_{j \in \{2, 3, 4\},\ j \ne i} b_{ji}\, f(V_j) \quad (i \in \{1, \dots, 5\}).$$

The population output is the piecewise linear function

$$f(V) = \begin{cases} 0, & V < V_{min}, \\ (V - V_{min})/(V_{max} - V_{min}), & V_{min} \le V < V_{max}, \\ 1, & V \ge V_{max}, \end{cases}$$

with $V_{min} < V_{max}$. The slow variables satisfy

$$\tau_{hNaP}(V_i)\, \dot h_{NaPi} = h_{\infty NaP}(V_i) - h_{NaPi} \quad (i \in \{1, 5\}), \qquad \tau_{AD}\, \dot m_{ADi} = k_{AD}\, f(V_i) - m_{ADi} \quad (i \in \{2, 3, 4\}),$$

with

$$m_{NaP}(V) = \bigl(1 + e^{(V - V_{mNaP})/k_{mNaP}}\bigr)^{-1}, \quad h_{\infty NaP}(V) = \bigl(1 + e^{(V - V_{hNaP})/k_{hNaP}}\bigr)^{-1}, \quad \tau_{hNaP}(V) = \frac{\tau_{hNaPmax}}{\cosh\bigl((V - V_{\tau hNaP})/k_{\tau hNaP}\bigr)}, \quad m_K(V) = \bigl(1 + e^{(V - V_{mK})/k_{mK}}\bigr)^{-1}.$$

Here the conductances, $C$, $\tau_{AD}$, $\tau_{hNaPmax}$ and $k_{AD}$ are positive, the weights
$a_{12}, a_{51}, b_{ji}, c_{ki}$ and the drives $d_1$ (pontine), $d_2$ (retrotrapezoid) and $d_3$ (hypercapnic, to the
late-expiratory population only) are nonnegative, the reversal potentials are real constants, and the slope
parameters $k_{mNaP}$, $k_{hNaP}$, $k_{\tau hNaP}$ and $k_{mK}$ are nonzero real constants (the nonvanishing of the slopes
is a page restriction, needed for the displayed formulas to be defined; not a statement of the source).
In the source, hypercapnia is represented by increasing $d_3$, hypercapnic hypoxia by decreasing $d_1$, and the quantal
slowing of the pre-Bötzinger rhythm by decreasing $\bar g_{SynE}$ in populations $1$ and $2$.

## Depends on

## Proof depends on

## Sources

- J. E. Rubin, B. J. Bacak, Y. I. Molkov, N. A. Shevtsova, J. C. Smith and I. A. Rybak, "Interacting oscillations in neural control of breathing: modeling and qualitative analysis", *Journal of Computational Neuroscience* 30(3) (2010), 607–632, <https://doi.org/10.1007/s10827-010-0281-0>; PubMed Central author manuscript full text (JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3648224/>, Section 2.1 (Equations (1)–(18): the five populations, the voltage equations, the currents, the piecewise linear output function, and the slow inactivation and adaptation variables) and Section 2.2 (default parameter values; $d_3$ for hypercapnia, $d_1$ for hypercapnic hypoxia, $\bar g_{SynE}$ for quantal slowing). The model extends the authors' earlier reduced model of the Bötzinger and pre-Bötzinger core by the late-expiratory population and its connections; that extension is the paper's model contribution, and the bifurcation and phase-plane results are not stated here.
