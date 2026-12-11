# WCAG 2.2 relative luminance, contrast, and target-size specification

The sRGB
formula gives luminance in `[0, 1]`; valid luminances give contrast in `[1, 21]`.
The remaining clauses characterize the unrounded ratio test and the conditional AA/AAA
text, non-text, and pointer-target criteria. The angle calculation places 24 nominal
reference pixels in the rounding interval for approximately 0.51 degrees; it asserts no
exact physical-angle identity or measurement error bound.

The pre-May-2021 linearization threshold was 0.03928. Both thresholds select the same
branch on eight-bit channels, so the change has no effect on this channel domain.
Scope, adjacent colours, and exceptions must be supplied according to each cited criterion;
these predicates assess those individual criteria, not complete WCAG conformance or acuity.

## Sources

- W3C, *Web Content Accessibility Guidelines (WCAG) 2.2*, Recommendation, 12 December 2024, https://www.w3.org/TR/2024/REC-WCAG22-20241212/, glossary entries relative luminance, contrast ratio, large scale (text), and CSS pixel; SC 1.4.3, 1.4.6, 1.4.11, 2.5.5, and 2.5.8. The sRGB linearization is from IEC 61966-2-1:1999, *Default RGB colour space — sRGB*.
