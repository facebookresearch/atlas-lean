# Voice onset time

For a word-initial stop with an identifiable release and an identifiable onset of glottal pulsing, voice onset time (VOT) is the time of the onset minus the time of the release. It is a signed acoustic measurement on this token, not a consonant label.

On a common time axis in milliseconds, mark the stop release $r$ (the burst) and the onset $v$ of the relevant voicing. For the straightforward cases here, pulsing either begins during the closure and continues through release, or begins at or after release. Record

$$
\mathrm{VOT}=v-r.
$$

If release is at 120 ms and pulsing begins at 148 ms, the lag is +28 ms. If pulsing begins at 104 ms and continues through that same release, the lead is −16 ms. Simultaneous landmarks give zero. A missing burst is *not* simultaneity: record that this protocol cannot supply a value, rather than entering zero.

Try this with the Thai stops in the wideband spectrograms in Figure 1 of Abramson and Whalen: cover the category labels, mark the two events on each trace, and compare the sign of each interval with the descriptions of lead and lag in §1.1. The [speech signal model](../../signal-processing/speech-audio-and-music-computation/linear-predictive-model-of-speech.md) explains how a short stretch of voiced excitation differs from noise. Fitting that model is not required to place the landmarks, and neither a model coefficient nor a VOT value assigns a phoneme by itself.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. S. Abramson and D. H. Whalen, [“Voice Onset Time (VOT) at 50”](https://pmc.ncbi.nlm.nih.gov/articles/PMC5665574/), §1.1, “First definition,” and Figure 1: the acoustic landmarks, zero at release, voicing lead and lag, and the language-specific interpretation of boundaries.
