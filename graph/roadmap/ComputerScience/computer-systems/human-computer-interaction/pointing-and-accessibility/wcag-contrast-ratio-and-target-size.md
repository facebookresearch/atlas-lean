# Contrast ratio, relative luminance and target size in WCAG 2.2

The linked Lean specification is a wanted statement about individual WCAG 2.2 criteria, not a test of full conformance.

**Relative luminance.** For each of the red, green and blue channel codes $c_8\in\{0,\ldots,255\}$, set $c_s=c_8/255$. The [linearized value](linear-channel.md) is $c_s/12.92$ if $c_s\le0.04045$, and $((c_s+0.055)/1.055)^{2.4}$ otherwise. The historical threshold $0.03928$ and the current threshold $0.04045$ select the same branch for all 256 codes. If $R,G,B$ are the linearized channels, [relative luminance](relative-luminance.md) is $0.2126R+0.7152G+0.0722B$ and lies in $[0,1]$.

**Contrast ratio.** For real inputs $u,v$, the Lean [ratio](contrast-ratio.md) is $(\max(u,v)+0.05)/(\min(u,v)+0.05)$, with value zero if the denominator is zero. For luminances $u,v\in[0,1]$ this belongs to $[1,21]$. The [ratio test](meets-ratio.md) at $r$:1 holds exactly when this ratio is at least $r$, without rounding.

**Text contrast.** For text and images of text, excluding incidental content and logotypes, [SC 1.4.3 (AA)](text-aa.md) requires at least $3$:1 for large-scale text and $4.5$:1 otherwise; [SC 1.4.6 (AAA)](text-aaa.md) requires $4.5$:1 and $7$:1 respectively. [Large-scale text](large-scale.md) means at least 18 points, at least 14 points in bold, or an equivalent large size for a Chinese, Japanese or Korean font under the criterion's definition.

**Non-text contrast.** [SC 1.4.11](non-text-contrast.md) tests the contrast against every adjacent colour in the supplied set. Required interface or state information outside its own exception needs at least $3$:1 against each colour. Required graphical information outside its own exception independently needs the same contrast.

**Pointer targets.** For a target of nonnegative width and height in CSS pixels, [SC 2.5.8 (AA)](target-aa.md) requires both dimensions to be at least 24, unless the spacing, equivalent-control, inline, user-agent-control or essential exception applies. [SC 2.5.5 (AAA)](target-aaa.md) requires both dimensions to be at least 44, unless its equivalent-control, inline, user-agent-control or essential exception applies; it has no spacing exception. Each exception flag stands for the full facts specified by that criterion. With the [nominal reference-pixel angle](reference-pixel-angle-estimate.md) of $0.0213$ degrees, the angle calculation is the strict inequality $0.505<24\cdot0.0213<0.515$ in degrees. It does not bound measurement error or give the physical angle of an arbitrary display pixel.

The criteria do not model an individual reader's acuity or predict a discontinuous change in legibility at a contrast threshold.

## Sources

- W3C, *Web Content Accessibility Guidelines (WCAG) 2.2*, W3C Recommendation, 12 December 2024 version, [source text](https://www.w3.org/TR/2024/REC-WCAG22-20241212/): glossary entries *relative luminance* (formula, 0.04045 threshold and the note on 0.03928), *contrast ratio* (formula and its range 1 to 21), *large scale (text)*, *CSS pixel* (visual angle about 0.0213 degrees); Success Criteria 1.4.3, 1.4.6, 1.4.11, 2.5.5 and 2.5.8.
- IEC 61966-2-1:1999, *Multimedia systems and equipment — Colour measurement and management — Part 2-1: Colour management — Default RGB colour space — sRGB*, International Electrotechnical Commission, 1999: the source of the linearization that WCAG quotes.
