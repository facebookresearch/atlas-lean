# Contrast ratio, relative luminance and target size in WCAG 2.2

WCAG 2.2 specifies contrast ratios for legibility and minimum pointer-target sizes in CSS pixels.

**Relative luminance (definition).** For an sRGB colour with 8-bit channels, set $c_s = c_{8}/255$ for $c \in \{R, G, B\}$ and linearize: $c = c_s/12.92$ if $c_s \le 0.04045$, else $c = \big((c_s + 0.055)/1.055\big)^{2.4}$. Then $L = 0.2126R + 0.7152G + 0.0722B$. (Before May 2021 the threshold read 0.03928; the guideline notes the change has no practical effect.)

**Contrast ratio (definition).** Given foreground and background relative luminances $u,v$, take $L_1=\max(u,v)$ and $L_2=\min(u,v)$. Then $\mathrm{CR}=(L_1+0.05)/(L_2+0.05)$. This orders by luminance, not by the foreground/background role. A pair meets a required ratio of $r$:1 when $\mathrm{CR}\ge r$, compared before rounding for display.

Relative luminance ranges from 0 to 1; the contrast ratio ranges from 1:1 to 21:1 (WCAG glossary).

**WCAG 2.2 thresholds.** For text and images of text within scope, SC 1.4.3 (AA) calls for a contrast ratio of at least 4.5:1, or 3:1 for large-scale text (at least 18 point, or 14 point bold, or the equivalent size for Chinese, Japanese or Korean fonts). SC 1.4.6 (AAA) raises these to 7:1 and 4.5:1 respectively. Both exclude incidental text and logotypes. SC 1.4.11 sets a minimum of 3:1 against adjacent colors for visual information needed to identify interface components and their states, or to understand graphics, subject to its exceptions.

SC 2.5.8 (AA) sets the minimum pointer target at 24 × 24 CSS pixels, with spacing, equivalent-control, inline, user-agent-control and essential exceptions. SC 2.5.5 (AAA) uses 44 × 44 CSS pixels, with its own equivalent-control, inline, user-agent-control and essential exceptions. The reference CSS pixel subtends about 0.0213°, so 24 reference pixels subtend about 0.51°.

**Example.** Grey #767676 on white has $\mathrm{CR} \approx 4.54$ and passes the 4.5:1 normal-text threshold; #777777 has $\approx 4.48$ and falls short of it. A conformance threshold is a sharp cut through a continuous quantity: it is not a claim that legibility changes abruptly at 4.5.

**Boundary.** These thresholds are the conformance requirements of the cited WCAG version. They do not predict an individual reader’s acuity.

## Depends on

None.

## Proof depends on

None.

## Expansion

The following checks are algebraic consequences of the definitions. Since $L_2+0.05>0$, the unrounded pass test can equivalently be written $L_1+0.05\ge r(L_2+0.05)$. In the 8-bit channel formula $10/255\le0.04045<11/255$: codes 0 through 10 take the linear branch and 11 through 255 take the power branch.

Both linearization branches are increasing, with an upward step of about $2.3\times10^{-9}$ at the threshold. Each luminance coefficient is positive and the three sum to one. Thus black alone has luminance 0 and white alone has luminance 1. Their pair gives $1.05/0.05=21$ and no other pair reaches 21. A ratio of 1 occurs exactly when the two luminances agree, even for different hues.

## Sources

- W3C, *Web Content Accessibility Guidelines (WCAG) 2.2*, W3C Recommendation, 12 December 2024 version, [source text](https://www.w3.org/TR/2024/REC-WCAG22-20241212/): glossary entries *relative luminance* (formula, 0.04045 threshold and the note on 0.03928), *contrast ratio* (formula and its range 1 to 21), *large scale (text)*, *CSS pixel* (visual angle about 0.0213 degrees); Success Criteria 1.4.3, 1.4.6, 1.4.11, 2.5.5 and 2.5.8.
- IEC 61966-2-1:1999, *Multimedia systems and equipment — Colour measurement and management — Part 2-1: Colour management — Default RGB colour space — sRGB*, International Electrotechnical Commission, 1999: the source of the linearization that WCAG quotes.
