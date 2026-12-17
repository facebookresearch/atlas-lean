# Report a three-station section

Can two reference waters account for the tracer in a third bottle? Make a prediction using salinity alone before uncovering the third tracer value. The transect below is **illustrative**, not a measured cruise or a reconstruction of the Pacific bottle record.

## Station sheet

Three bottles were taken along one section on the same day at the same nominal pressure. For this calculation treat their values as exact. Use a common salt-mass basis and report tracer amount per kilogram of water sample. Assume the first and last bottles represent the only two source waters of the middle bottle. That last sentence is a physical hypothesis, not a property of the table.

| Station (in track order) | Salt mass per sample mass (g/kg) | Dissolved tracer (µmol/kg) |
| --- | ---: | ---: |
| A, reference | 30 | 6 |
| X, test bottle | 32 | 8 |
| B, reference | 36 | 18 |

## Make the prediction

Cover the 8 in the table. Take a positive total water mass. Its salt balance says $32=(1-f_B)30+f_B36$, so $2=6f_B$. One third of the sample mass is from B and two thirds from A. Applying those same weights to the endmember tracer values gives

$$
C_{\rm mix}=\tfrac23(6)+\tfrac13(18)=10\ \mathrm{\mu mol/kg}.
$$

Uncover the measurement: the [salinity-based residual](salinity-two-endmember-tracer-residual.md) is $R=8-10=-2$ µmol/kg. In contrast, a bottle with the same salinity and a tracer value of 10 lies on the conservative line. That agreement would not prove that the two-endmember model is the only explanation.

## Two accounts of the same bottle

- **Net removal.** Keep both endmembers fixed. Removal of 2 µmol per kilogram of mixture after mixing gives the observed 8. The deficit by itself does not say what removed it.
- **No removal.** Keep both salinities and A's tracer value fixed, but suppose the B water that actually reached X contained 12 rather than the 18 measured at the reference station. Conservative mixing then gives $(2/3)6+(1/3)12=8$. The B reference was unrepresentative of X's source.

Both accounts fit X and the recorded reference measurements; they make different claims about the water on the way to X. This is why [*The dynamics of conservative mixing in estuaries*](https://doi.org/10.2307/1351543), abstract, warns that time-varying endmembers can bend a mixing plot even for a conservative constituent. A new sample of the upstream B water at the relevant time would address the second claim. Paired dissolved and particulate observations could test a biological-transfer interpretation of the first. With field data, retain uncertainty and flags rather than treating every nonzero residual as a detected departure.

**Hand in a section report.** Plot the two references and X on tracer versus salinity axes; mark the predicted and measured X separately. Beside it, place a plankton tow from the upper water column and a core slice from the seafloor. Label where, when and over what depth interval each sample was taken. Conclude which joint hypothesis the arithmetic rejects and which causal question the three bottles leave unanswered.

## Check against a published exercise

In Dijkstra's [*Dynamical Oceanography*, ch. 1, exercise 1.1, “Mixing,” v2](https://www.staff.science.uu.nl/~dijks101/DO/solution_1.1.pdf), the **saltier** endmember is named A. Its salinity is 35.5, the other's is 34.5, and the reported mixture is 34.85, all on the exercise's ppt scale. The saltier fraction from salinity is $(34.85-34.5)/(35.5-34.5)=0.35$, not 0.65. With that fraction and the exercise's constant-heat-capacity balance, A at 5 °C and B at 2 °C predict 3.05 °C. The reported 3 °C is 0.05 °C below that prediction; using temperature alone instead gives an A fraction of one third. The two estimates agree in orientation but not exactly in value. No measurement uncertainties are given here to distinguish rounding from a physical departure, much less to identify heat loss. The exercise approximates equal densities to interpret the mass weights as volume shares. No such approximation is needed for the mass fractions in the station sheet.
