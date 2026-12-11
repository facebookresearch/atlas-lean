# Wells–Riley equation

Consider a well-mixed room with steady ventilation (outdoor-air supply) rate $Q > 0$, containing
$I \ge 0$ infectors who each emit infectious quanta at rate $q > 0$, and susceptibles who breathe
at pulmonary ventilation rate $p > 0$ for an exposure time $t > 0$. Assume that the quanta
concentration is at its steady state $Iq/Q$ throughout the exposure, so that each susceptible
inhales the dose $Iqpt/Q$; that the number of quanta a susceptible inhales is Poisson with mean
equal to the inhaled dose; and that a susceptible is infected exactly when it inhales at least one
quantum. Then a dose of one quantum infects with probability $1 - e^{-1}$, the property that
defines a quantum, and the probability that a susceptible is infected is

$$P = 1 - \exp\!\left(-\frac{I q p t}{Q}\right).$$

The expected number of new cases among $S$ susceptibles is $SP$. For a target infection probability
$P^\ast \in (0,1)$, the condition $P \le P^\ast$ holds if and only if

$$Q \ \ge\ \frac{I q p t}{-\ln(1 - P^\ast)} .$$

## Remarks

The source's claims beyond the statement above. “the quantum generation rate (q) by a COVID-19
infector was obtained using a reproductive number-based fitting approach” — H. Dai and B. Zhao
(2020), publisher’s *Additional Details*, “Description”, doi:10.1007/s12273-020-0703-5.

## Sources

- H. Dai, B. Zhao, "Association of the infection probability of COVID-19 with ventilation rates in
  confined spaces", Building Simulation 13 (2020), abstract (Wells–Riley equation with a fitted
  quantum generation rate), <https://doi.org/10.1007/s12273-020-0703-5> (PMC7398856).
- E. C. Riley, G. Murphy, R. L. Riley, "Airborne spread of measles in a suburban elementary
  school", American Journal of Epidemiology 107 (1978) 421-432 (original form of the equation),
  <https://doi.org/10.1093/oxfordjournals.aje.a112560>.
- W. F. Wells, "Airborne contagion and air hygiene: an ecological study of droplet infections",
  Harvard University Press for the Commonwealth Fund (1955), Chapter XI: Ninth Postulate, p. 123
  (the response to inhaled contagium is quantal and follows the Poisson relation, a quantum
  infecting 63.2 per cent of exposed hosts by definition), and "The quantum of contagium", p. 124
  (inhaling more than one quantum induces no more than one case, and the negative natural logarithm
  of the uninfected fraction is the mean number of quanta inhaled),
  <https://books.google.com/books?id=T8nVAAAAMAAJ>.
