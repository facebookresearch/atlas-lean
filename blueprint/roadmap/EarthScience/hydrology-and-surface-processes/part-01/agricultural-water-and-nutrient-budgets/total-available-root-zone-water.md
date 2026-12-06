# Total available root-zone water

Total available water is defined as the difference between field-capacity and wilting-point storage over a fixed root zone. It measures the depth of water in that reference band, not the current total water stock.

Fix a field of horizontal area $A>0$ and a root zone of fixed depth $Z_r>0$ (m). Fix volumetric contents $\theta_{\mathrm{fc}}$ at field capacity, $\theta_{\mathrm{wp}}$ at wilting point, and $\theta_{sat}$ at saturation, all in m³/m³, satisfying

$$
0 \le \theta_{\mathrm{wp}} \le \theta_{\mathrm{fc}} \le \theta_{sat} \le 1 .
$$

Write $S(\theta)=1000\,Z_r\,\theta$ for the root-zone storage (mm) at volumetric content $\theta$. The **total available root-zone water** is the storage difference between the two reference contents:

$$
\mathrm{TAW}(Z_r,\theta_{\mathrm{fc}},\theta_{\mathrm{wp}}) = S(\theta_{\mathrm{fc}}) - S(\theta_{\mathrm{wp}}) = 1000\,Z_r\,(\theta_{\mathrm{fc}}-\theta_{\mathrm{wp}}) .
$$

The result is a depth of water in mm over the fixed field area, so 1 mm equals 1 L per m$^2$. The factor $1000$ converts the metre product $Z_r(\theta_{\mathrm{fc}}-\theta_{\mathrm{wp}})$ to millimetres. On the stated domain, $0 \le \mathrm{TAW} \le 1000\,Z_r$. The endpoint $\mathrm{TAW}=0$ is included and occurs exactly when $\theta_{\mathrm{wp}}=\theta_{\mathrm{fc}}$. The definition has no denominators.

## Interpretation

- Water above field capacity drains out of the root zone soon after rain or irrigation, so it is not counted. Water below the wilting point is held too tightly for roots to extract. TAW is the band between those two levels.
- TAW is a fixed property of the soil and the chosen root depth. It is not a time-varying state. The daily water state is tracked separately, as storage or depletion relative to field capacity.
- $\theta_{\mathrm{fc}}$ and $\theta_{\mathrm{wp}}$ are treated here as given single values for the whole root zone. Deriving them for layered soils, for example as depth-weighted averages, is outside this definition.
- When roots deepen over a season, $Z_r$ is evaluated per period. This page fixes $Z_r$ for the field and period under consideration.
- The fraction of TAW a crop can use without stress, and the stress response once that fraction is used up, are separate definitions. They are not part of this page.

## Depends on

- [Root-zone water storage from volumetric content](root-zone-water-content-and-storage.md) supplies the storage map $S(\theta)=1000\,Z_r\,\theta$. TAW is defined as the difference of that map at the two reference contents.

## Proof depends on

None.

## Sources

- Allen, Pereira, Raes and Smith, *Crop Evapotranspiration: Guidelines for Computing Crop Water Requirements*, FAO Irrigation and Drainage Paper 56, 1998, Chapter 8, eq. 82 ($\mathrm{TAW}=1000(\theta_{\mathrm{FC}}-\theta_{\mathrm{WP}})Z_r$): [FAO-56 Chapter 8](https://www.fao.org/4/x0490e/x0490e0e.htm)
- Brouwer, C., Goffeau, A. and Heibloem, M. (1985), *Irrigation Water Management: Training Manual No. 1, Introduction to Irrigation*, FAO, provisional edition, [Chapter 2, “Soil and water”, §§2.3.1–2.3.4 and 2.4](https://www.fao.org/4/R4082E/r4082e03.htm): moisture content, saturation, field capacity, wilting point and available water.
