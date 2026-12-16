# Contrast Ratio

The contrast ratio of two luminances $u$ and $v$ is
$(\max(u, v) + 0.05) / (\min(u, v) + 0.05)$, independent of which one is the foreground; when
$\min(u, v) = -0.05$ the denominator is $0$ and the value is $0$. WCAG 2.2 defines the contrast
ratio as $(L_1 + 0.05) / (L_2 + 0.05)$, with $L_1$ and $L_2$ the relative luminances of the
lighter and the darker colour.
